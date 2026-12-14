import SmithTensorSplit

/-! Canonical destabilizing filtrations over an arbitrary field. We minimize
on the bounded box of the initial test. This avoids a full-rank hypothesis
and keeps the symmetry argument available even for zero families. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K}
    {p : ∀ l, Law (A l)} {M N : ∀ l, Matrix (A l) (A l) K}
    {z : ∀ l, A l → ℝ} {B : ℝ}

def expense (p : ∀ l, Law (A l)) (z : ∀ l, A l → ℝ) :=
  ∑ l, (p l).mean (Real.exp ∘ z l)

def Admissible (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l))
    (M : ∀ l, Matrix (A l) (A l) K) (z : ∀ l, A l → ℝ) :=
  (∀ l, Adapted (p l) (M l)) ∧ ∀ j x, act t (c j) M x ≠ 0 → 0 ≤ ∑ l, z l (x l)

def Bounds (A : L → Type) (B : ℝ) : Set (∀ l, A l → ℝ) :=
  Set.Icc (fun _ _ => -B) (fun _ _ => B)

def Minimal (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) (B : ℝ)
    (M : ∀ l, Matrix (A l) (A l) K) (z : ∀ l, A l → ℝ) :=
  Admissible t c p M z ∧ z ∈ Bounds A B ∧
    ∀ N w, Admissible t c p N w → w ∈ Bounds A B → expense p z ≤ expense p w

omit [DecidableEq L] in
theorem minimum (h : Admissible t c p M z) (hb : z ∈ Bounds A B) :
    ∃ N w, Minimal t c p B N w := by
  classical
  let R (S : Set (∀ l, A l)) := ∃ M : ∀ l, Matrix (A l) (A l) K,
    (∀ l, Adapted (p l) (M l)) ∧ ∀ x, x ∈ S ↔ ∃ j, act t (c j) M x ≠ 0
  let V (S : {S // R S}) := ⋂ x ∈ S.val, {w : ∀ l, A l → ℝ | 0 ≤ ∑ l, w l (x l)}
  let W := {w | ∃ M, Admissible t c p M w}
  have eq : W = ⋃ S, V S := by
    ext w
    simp only [W,Set.mem_ofPred,Set.mem_iUnion,V,Set.mem_iInter,Admissible]
    constructor
    · rintro ⟨P,hd,hx⟩
      exact ⟨⟨{x | ∃ j, act t (c j) P x ≠ 0},P,hd,fun _ => Iff.rfl⟩,
        fun x ⟨j,hj⟩ => hx j x hj⟩
    · rintro ⟨⟨S,P,hd,hs⟩,hx⟩
      exact ⟨P,hd,fun j x h => hx x ((hs x).mpr ⟨j,h⟩)⟩
  have hc : IsClosed W := by
    rw [eq]
    exact isClosed_iUnion_of_finite fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hk : IsCompact (Bounds A B ∩ W) := isCompact_Icc.inter_right hc
  have hn : (Bounds A B ∩ W).Nonempty := ⟨z,hb,M,h⟩
  have he : Continuous (expense p) := by unfold expense Law.mean; simp only [Function.comp_def]; fun_prop
  obtain ⟨w,hw,hmin⟩ := hk.exists_isMinOn hn he.continuousOn
  obtain ⟨N,hN⟩ := hw.2
  exact ⟨N,w,hN,hw.1,fun P u hu hb' => hmin ⟨hb',P,hu⟩⟩

private theorem positive_gap {x y : ℝ} (h : x ≠ y) :
    2 * Real.exp ((x+y)/2) < Real.exp x + Real.exp y := by
  have hh := strictConvexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) h
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (x+y)/2 = (1:ℝ)/2*x + 1/2*y by ring]
  linarith

omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem expense_midpoint {w : ∀ l, A l → ℝ} (hp : ∀ l i, 0 < (p l).w i)
    (h : 2 * expense p (fun l i => (z l i + w l i)/2) ≥ expense p z + expense p w) :
    z = w := by
  let g (l : L) (i : A l) := (p l).w i *
    (Real.exp (z l i) + Real.exp (w l i) - 2*Real.exp ((z l i+w l i)/2))
  have hg (l : L) (i : A l) : 0 ≤ g l i := by
    unfold g
    apply mul_nonneg (hp l i).le
    by_cases he : z l i = w l i
    · rw [he,show (w l i+w l i)/2 = w l i by ring]; linarith
    · exact sub_nonneg.mpr (positive_gap he).le
  have hf : ∑ l, ∑ i, g l i ≤ 0 := by
    simp only [g,mul_sub,mul_add,mul_left_comm ((p _).w _) 2, sum_sub_distrib,
      sum_add_distrib,← Finset.mul_sum]
    simp only [expense,Law.mean,Function.comp_apply] at h
    linarith
  funext l i
  have hi : g l i ≤ 0 := (single_le_sum (f := g l) (fun k _ => hg l k) (mem_univ i)).trans
    ((single_le_sum (f := fun m => ∑ j, g m j)
      (fun m _ => sum_nonneg fun j _ => hg m j) (mem_univ l)).trans hf)
  by_contra he
  exact hi.not_gt (mul_pos (hp l i) (sub_pos.mpr (positive_gap he)))

/-- Uniqueness of the minimizing filtration under changed bases. Neither the
probability laws nor the test need be uniform or integral. -/
theorem Minimal.agree (hp : ∀ l i, 0 < (p l).w i) (h : Minimal t c p B M z)
    (hn : Admissible t c p N z) :
    ∀ l, (N l * (M l)⁻¹).BlockTriangular (fun i => -z l i) := by
  classical
  choose C R S σ π he hs hc hr hm ha hb using
    fun l => common_split (h.1.1 l) (hn.1 l) (z l) (z l)
  let u := fun l i => z l (σ l i)
  let v := fun l i => z l (π l (σ l i))
  let w := fun l i => (u l i + v l i)/2
  have hw : w ∈ Bounds A B := by
    constructor <;> intro l i
    · exact le_trans (le_of_eq (show -B = (-B + -B)/2 by ring))
        (div_le_div_of_nonneg_right (add_le_add (h.2.1.1 l _) (h.2.1.1 l _)) (by norm_num))
    · exact le_trans (div_le_div_of_nonneg_right
        (add_le_add (h.2.1.2 l _) (h.2.1.2 l _)) (by norm_num))
        (le_of_eq (show (B + B)/2 = B by ring))
  have hf : Admissible t c p (fun l => S l * (C l * M l)) w := by
    refine ⟨hs,fun j => ?_⟩
    refine test_change (M := fun l => C l * M l) (z := fun l i => (z l i + z l (π l i))/2)
      (w := w) ?_ hm
    intro x hx
    have hu := test_change (h.1.2 j) hc x hx
    simp only [he] at hx
    have hv := test_change (hn.2 j) (w := fun l i => z l (π l i)) hr x hx
    simp only [div_eq_mul_inv,← Finset.sum_mul,sum_add_distrib]
    exact mul_nonneg (add_nonneg hu hv) (by norm_num)
  have heq : u = v := by
    apply expense_midpoint hp
    have hu : expense p u ≤ expense p z := sum_le_sum fun l _ => ha l
    have hv : expense p v ≤ expense p z := sum_le_sum fun l _ => hb l
    change 2 * expense p w ≥ expense p u + expense p v
    linarith [h.2.2 _ w hf hw]
  intro l
  have hπ (i : A l) : z l (π l i) = z l i := by
    simpa only [u,v,Equiv.apply_symm_apply] using
      (congrFun (congrFun heq l) ((σ l).symm i)).symm
  have hd := (hs l).1
  rw [det_mul] at hd
  exact same_split (h.1.1 l) (he l) (mul_ne_zero_iff.mp hd).2 (hc l)
    (fun i j hh => (hr l i j hh).trans_eq (hπ i))

/-- Preserve support separation and improve expense, with all symmetries
represented by block-triangular transformations of the output. -/
theorem canonical (hp : ∀ l i, 0 < (p l).w i) (h : Admissible t c p M z) :
    ∃ N w, Admissible t c p N w ∧ expense p w ≤ expense p z ∧
      ∀ P, Admissible t c p P w →
        ∀ l, (P l * (N l)⁻¹).BlockTriangular (fun i => -w l i) := by
  classical
  let B := ∑ l, ∑ i, |z l i|
  have hs (l : L) (i : A l) : |z l i| ≤ B :=
    (single_le_sum (f := fun i => |z l i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun l => ∑ i, |z l i|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l))
  have hb : z ∈ Bounds A B := ⟨fun l i => (abs_le.mp (hs l i)).1,
    fun l i => (abs_le.mp (hs l i)).2⟩
  obtain ⟨N,w,hw⟩ := minimum h hb
  exact ⟨N,w,hw.1,hw.2.2 M z h hb,fun _ hp' => hw.agree hp hp'⟩

#print axioms minimum
#print axioms Minimal.agree
#print axioms canonical
end
end SmithMixed.Flag.Joint
