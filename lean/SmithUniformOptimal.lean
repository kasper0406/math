import SmithFlagRepeatProduct

/-! A least-square destabilizing witness for a finite passive family.
This is the finite-support optimization in Barez, Sections 3 and 4. -/
namespace SmithMixed.Flag.Optimal
open Price Matrix Finset
noncomputable section

variable {L : Type} [Fintype L] {A : L → Type} [∀ l, Fintype (A l)]

abbrev Weights (A : L → Type) := ∀ l, A l → ℝ
abbrev Moves (K : Type) (A : L → Type) := ∀ l, Matrix (A l) (A l) K

def energy (z : Weights A) : ℝ := ∑ l, ∑ i, (z l i)^2

def mean (p : ∀ l, Law (A l)) (z : Weights A) := ∑ l, (p l).mean (z l)
def score (z : Weights A) (x : ∀ l, A l) := ∑ l, z l (x l)

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] [∀ l, DecidableEq (A l)]

def Feasible (t : I → Chart E A) (c : I → E → K) (p : ∀ l, Law (A l))
    (b m : ℝ) (M : Moves K A) (z : Weights A) :=
  (∀ l, (M l).det ≠ 0) ∧ mean p z ≤ m ∧
  ∀ j x, act (t j) (c j) M x ≠ 0 → b ≤ score z x

def Least (t : I → Chart E A) (c : I → E → K) (p : ∀ l, Law (A l))
    (b m : ℝ) (M : Moves K A) (z : Weights A) :=
  Feasible t c p b m M z ∧ ∀ N w, Feasible t c p b m N w → energy z ≤ energy w

variable {t : I → Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
  {b m : ℝ} {M : Moves K A} {z : Weights A}

omit [Fintype I] in
theorem closed (t : I → Chart E A) (c : I → E → K) (p : ∀ l, Law (A l))
    (b m : ℝ) : IsClosed {z | ∃ M, Feasible t c p b m M z} := by
  classical
  let R (S : Set (∀ l, A l)) := ∃ M : Moves K A, (∀ l, (M l).det ≠ 0) ∧
    ∀ x, x ∈ S ↔ ∃ j, act (t j) (c j) M x ≠ 0
  let V (S : {S // R S}) := {z : Weights A | mean p z ≤ m} ∩
    ⋂ x ∈ S.val, {z : Weights A | b ≤ score z x}
  have eq : {z | ∃ M, Feasible t c p b m M z} = ⋃ S, V S := by
    ext z
    simp only [Set.mem_ofPred,Set.mem_iUnion,V,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨M,hd,hm,hx⟩
      exact ⟨⟨{x | ∃ j, act (t j) (c j) M x ≠ 0},M,hd,fun _ => Iff.rfl⟩,
        hm,fun x ⟨j,hj⟩ => hx j x hj⟩
    · rintro ⟨⟨S,M,hd,hs⟩,hm,hx⟩
      exact ⟨M,hd,hm,fun j x h => hx x ((hs x).mpr ⟨j,h⟩)⟩
  rw [eq]
  refine isClosed_iUnion_of_finite fun S => IsClosed.inter
    (isClosed_le ?_ continuous_const) (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const ?_)
  · unfold mean Law.mean
    fun_prop
  · unfold score
    fun_prop

omit [∀ l, DecidableEq (A l)] in
theorem bounded (z : Weights A) {w : Weights A} (h : energy w ≤ energy z) :
    w ∈ Set.Icc (fun _ _ => -(energy z + 1)) (fun _ _ => energy z + 1) := by
  have hw (l : L) (i : A l) : (w l i)^2 ≤ energy z :=
    le_trans (single_le_sum (f := fun i => (w l i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
      ((single_le_sum (f := fun j => ∑ i, (w j i)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ l)).trans h)
  constructor <;> intro l i <;> nlinarith [hw l i, sq_nonneg (w l i + 1),sq_nonneg (w l i - 1)]

omit [Fintype I] in
theorem least (h : Feasible t c p b m M z) :
    ∃ N w, Least t c p b m N w := by
  let S := {w | ∃ N, Feasible t c p b m N w}
  let T : Set (Weights A) :=
    Set.Icc (fun _ _ => -(energy z + 1)) (fun _ _ => energy z + 1)
  have hc : IsCompact (T ∩ S) := isCompact_Icc.inter_right (closed t c p b m)
  have hn : (T ∩ S).Nonempty := ⟨z,bounded z le_rfl,M,h⟩
  have he : Continuous (energy (A := A)) := by unfold energy; fun_prop
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hn he.continuousOn
  obtain ⟨N,hN⟩ := hw.2
  refine ⟨N,w,hN,fun P u hu => ?_⟩
  rcases le_total (energy u) (energy z) with hl | hl
  · exact hmin ⟨bounded z hl,P,hu⟩
  · exact (hmin (show z ∈ T ∩ S from ⟨bounded z le_rfl,M,h⟩)).trans hl

omit [Fintype I] in
theorem instability (h : ¬ Passive t c p) : ∃ b m M z, m < b ∧ Least t c p b m M z := by
  unfold Passive at h
  push Not at h
  obtain ⟨M,hd,z,b,hb,hlt⟩ := h
  obtain ⟨N,w,hw⟩ := least (p := p) (b := b) (m := mean p z) (M := M) (z := z)
    (t := t) (c := c) ⟨hd,le_rfl,hb⟩
  exact ⟨b,mean p z,N,w,hlt,hw⟩

omit [∀ l, DecidableEq (A l)] in
theorem midpoint_energy (z w : Weights A) :
    4 * energy (fun l i => (z l i + w l i) / 2) + energy (z-w) =
      2 * energy z + 2 * energy w := by
  simp only [energy,mul_sum,← sum_add_distrib,Pi.sub_apply]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype I] in
theorem rigid {w : Weights A} (hz : Least t c p b m M z)
    (hw : Feasible t c p b m M w) (he : energy w ≤ energy z) : z = w := by
  have hf : Feasible t c p b m M (fun l i => (z l i + w l i) / 2) := by
    refine ⟨hw.1,?_,fun j x h => ?_⟩
    · have h1 := hz.1.2.1
      have h2 := hw.2.1
      simp only [mean,Law.mean,div_eq_mul_inv,← mul_assoc,mul_add,← sum_mul,sum_add_distrib] at *
      linarith
    · have h1 := hz.1.2.2 j x h
      have h2 := hw.2.2 j x h
      simp only [score,div_eq_mul_inv,← sum_mul,sum_add_distrib] at *
      linarith
  have h0 : energy (z-w) ≤ 0 := by
    linarith [hz.2 _ _ hf,midpoint_energy z w]
  funext l i
  have h1 : (z l i - w l i)^2 ≤ 0 :=
    le_trans (single_le_sum (f := fun i => ((z-w) l i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
      ((single_le_sum (f := fun j => ∑ i, ((z-w) j i)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ l)).trans h0)
  nlinarith

omit [Fintype I] in
theorem Least.transform (h : Least t c p b m M z)
    (N : Moves K A) (σ : ∀ l, Equiv.Perm (A l))
    (hs : ∀ l i, (p l).w (σ l i) = (p l).w i)
    (hn : ∀ l i j, N l i j ≠ 0 → z l j ≤ z l (σ l i))
    (hd : ∀ l, (N l * M l).det ≠ 0) :
    Least t c p b m (fun l => N l * M l) (fun l i => z l (σ l i)) := by
  refine ⟨⟨hd,?_,fun j => ?_⟩,fun R w hw => ?_⟩
  · have hh (l : L) : (p l).mean (fun i => z l (σ l i)) = (p l).mean (z l) := by
      rw [← Law.mean_map,law_perm (p l) (σ l) (hs l)]
    simpa only [mean,hh] using h.1.2.1
  · classical
    exact test_change (h.1.2.2 j) hn
  · exact le_trans (le_of_eq (sum_congr rfl fun l _ =>
      Equiv.sum_comp (σ l) (fun i => (z l i)^2))) (h.2 R w hw)

#print axioms least
#print axioms instability
#print axioms rigid
#print axioms Least.transform
end
end SmithMixed.Flag.Optimal
