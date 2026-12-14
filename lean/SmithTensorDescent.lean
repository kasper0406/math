import SmithTensorAlternant
import SmithDescentGalois

/-! Galois descent for arbitrary positive real flags. This extends
the normalized-row argument from uniform laws to all active laws. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K}
    {p : ∀ l, Law (A l)} {M N : ∀ l, Matrix (A l) (A l) K}
    {z : ∀ l, A l → ℝ} {B : ℝ}

theorem Minimal.normalized (h : Minimal t c p B M z) :
    ∃ N w, ∃ (f : ∀ l, A l → ℕ), Minimal t c p B N w ∧
      ∀ l, Function.Injective (f l) ∧ (N l).BlockTriangular (f l) ∧
        Optimal.Normal (w l) (N l) := by
  choose f hf ho using fun l => refine_order (p l).w
  choose R σ hs hr hd he using fun l => split (h.1.1 l) (z l) (f l) (ho l)
  let w := fun l i => z l (σ l i)
  have ht (l : L) : (R l * M l).BlockTriangular (f l) :=
    fun i j hlt => by by_contra hn; exact hlt.not_ge (he l i j hn)
  choose S hd' hs' ht' hn using fun l => Optimal.normalize (hf l) (ht l) (hd l) (w l)
  refine ⟨fun l => S l * (R l * M l),w,f,⟨⟨fun l => ⟨hd' l,?_⟩,
    fun j => test_change (test_change (h.1.2 j) hr) hs'⟩,?_,?_⟩,
    fun l => ⟨hf l,ht' l,hn l⟩⟩
  · intro i j hh
    exact le_of_not_gt fun h' => hh (ht' l (ho l j i h'))
  · exact ⟨fun l i => h.2.1.1 l (σ l i),fun l i => h.2.1.2 l (σ l i)⟩
  · intro P u hu hb
    refine le_trans (le_of_eq ?_) (h.2.2 P u hu hb)
    refine sum_congr rfl fun l _ => ?_
    change (p l).mean (fun i => (Real.exp ∘ z l) (σ l i)) = _
    rw [← Law.mean_map,law_perm _ _ (hs l)]

theorem Minimal.fixed (hp : ∀ l i, 0 < (p l).w i) (h : Minimal t c p B M z)
    (f : ∀ l, A l → ℕ)
    (hn : ∀ l, Function.Injective (f l) ∧ (M l).BlockTriangular (f l) ∧
      Optimal.Normal (z l) (M l))
    (φ : K →+* K) (hc : ∀ j e, φ (c j e) = c j e) :
    ∀ l, φ.mapMatrix (M l) = M l := by
  let N := fun l => φ.mapMatrix (M l)
  have hf : Admissible t c p N z := by
    refine ⟨fun l => ⟨(Optimal.map_det_ne φ M l).mpr (h.1.1 l).1,fun i j he =>
      (h.1.1 l).2 i j ((map_ne_zero_iff _ φ.injective).mp he)⟩,fun j x hx => h.1.2 j x ?_⟩
    rw [← map_ne_zero_iff _ φ.injective,← Optimal.map_act]
    simpa only [hc] using hx
  intro l
  obtain ⟨hi,ht,hN⟩ := hn l
  apply Optimal.unique hi ht hN _ _ (h.agree hp hf l)
  · intro i j hz
    change φ (M l i j) = _
    rw [hN i j hz,Matrix.one_apply]
    split <;> simp
  · rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.1.1 l).1),Matrix.mul_one]

theorem Balanced.lower (h : Balanced t c p) (ha : Admissible t c p M z) :
    (Fintype.card L : ℝ) ≤ expense p z := by
  have hh : 0 ≤ ∑ l, (p l).mean (z l) := by
    refine (h M ha.1).test _ 0 ?_
    intro x hx
    obtain ⟨j,hj⟩ := active.mp hx
    exact ha.2 j _ hj
  have he (l : L) : (p l).mean (z l) + 1 ≤ (p l).mean (Real.exp ∘ z l) := by
    have hu := (p l).mean_mono (f := fun i => z l i + 1)
      (g := Real.exp ∘ z l) (fun i _ => Real.add_one_le_exp (z l i))
    simpa only [Law.mean_add,Law.mean_const] using hu
  have hf := sum_le_sum (s := univ) (fun l _ => he l)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hf
  exact le_trans (le_add_of_nonneg_left hh) hf

variable {F : Type} [Field F]

theorem unmap (φ : K →+* F)
    (h : Balanced t (fun j e => φ (c j e)) p) : Balanced t c p := by
  intro N hn
  apply carries_iff.mpr
  intro w b hb
  refine (h (fun l => φ.mapMatrix (N l))
    (fun l => ⟨(Optimal.map_det_ne φ N l).mpr (hn l).1,fun i j he =>
      (hn l).2 i j ((map_ne_zero_iff _ φ.injective).mp he)⟩)).test w b ?_
  intro x hx
  obtain ⟨j,hj⟩ := active.mp hx
  rw [Optimal.map_act,map_ne_zero_iff _ φ.injective] at hj
  exact hb x (active.mpr ⟨j,hj⟩)

variable [Algebra K F] [IsGalois K F]

theorem galois [Nonempty L] (hp : ∀ l i, 0 < (p l).w i) :
    Balanced t (fun j e => algebraMap K F (c j e)) p ↔ Balanced t c p := by
  refine ⟨unmap _,fun h => ?_⟩
  by_contra hn
  obtain ⟨M,z,hm,ρ,_,hρ,hh⟩ := violation hn
  let B := ∑ l, ∑ i, |z l i|
  have hs (l : L) (i : A l) : |z l i| ≤ B :=
    (single_le_sum (f := fun i => |z l i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun l => ∑ i, |z l i|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l))
  have hb : z ∈ Bounds A B := ⟨fun l i => (abs_le.mp (hs l i)).1,
    fun l i => (abs_le.mp (hs l i)).2⟩
  obtain ⟨_,_,hmin⟩ := minimum hm hb
  obtain ⟨N,w,f,hN,hf⟩ := hmin.normalized
  have he (l : L) (i j : A l) : ∃ a : K, algebraMap K F a = N l i j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have eq := hN.fixed hp f hf σ.toRingEquiv.toRingHom (fun _ _ => σ.commutes _) l
    exact congrArg (fun H => H i j) eq
  choose P hP using he
  let Q : Optimal.Moves K A := fun l => Matrix.of (P l)
  have ht (l : L) : (algebraMap K F).mapMatrix (Q l) = N l := Matrix.ext (hP l)
  have ha : Admissible t c p Q w := by
    refine ⟨fun l => ⟨(Optimal.map_det_ne _ Q l).mp (ht l ▸ (hN.1.1 l).1),?_⟩,
      fun j x hx => hN.1.2 j x ?_⟩
    · intro i j hij
      apply (hN.1.1 l).2
      rw [← ht]
      exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr hij
    · rw [← funext ht,Optimal.map_act]
      exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr hx
  have hl := (h.lower ha).trans ((hN.2.2 M z hm hb).trans
    (sum_le_sum (s := univ) (fun l _ => hh l)))
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  exact hl.not_gt (mul_lt_of_lt_one_right (by positivity) hρ)


variable {E' J : Type} [Fintype E'] [Fintype I] [Fintype J] {A' : L → Type}
    [∀ l, Fintype (A' l)] [∀ l, DecidableEq (A' l)]
    {s : Chart E' A'} {d : J → E' → K} {q : ∀ l, Law (A' l)}

/-- A one-tensor hypothesis only over the algebraic closure suffices
for all finite families over a perfect ground field. -/
theorem perfect_product [PerfectField K] (hdet : RationalDetection (AlgebraicClosure K) L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (h : Balanced t c p) (h' : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  cases isEmpty_or_nonempty L with
  | inl he => exact empty_product h h'
  | inr hn =>
    let : IsGalois K (AlgebraicClosure K) := ⟨⟩
    have hc := (galois (F := AlgebraicClosure K) hp).mpr h
    have hd := (galois (F := AlgebraicClosure K) hq).mpr h'
    apply unmap (algebraMap K (AlgebraicClosure K))
    let φ := algebraMap K (AlgebraicClosure K)
    have hm : (fun j e => φ (times c d j e)) =
        times (fun j e => φ (c j e)) (fun j e => φ (d j e)) := by
      funext j e
      exact map_mul φ _ _
    rw [hm]
    exact hdet.product hp hq hc hd

#print axioms Minimal.normalized
#print axioms Minimal.fixed
#print axioms Balanced.lower
#print axioms galois
#print axioms perfect_product
end
end SmithMixed.Flag.Joint
