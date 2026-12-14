import SmithUniformPassive
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A common midpoint chart with both weighted exponential costs controlled.
All probability flags are allowed. The strict test refinement makes principal
minors available even when both testing weights and probabilities have ties. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {M N C S : Matrix I I K} {p : Law I}

theorem adapted_mul_inv (hm : Adapted p M) (hn : Adapted p N) :
    Adapted p (M * N⁻¹) := by
  let : Invertible N := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hn.1)
  have hM : M.BlockTriangular p.w := fun i j h => by
    by_contra he
    exact h.not_ge (hm.2 i j he)
  have hN : N.BlockTriangular p.w := fun i j h => by
    by_contra he
    exact h.not_ge (hn.2 i j he)
  refine ⟨?_,fun i j h => le_of_not_gt fun hh =>
    h ((hM.mul (blockTriangular_inv_of_blockTriangular hN)) hh)⟩
  rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero hm.1 (inv_ne_zero hn.1)

theorem split_det (hd : M.det ≠ 0) (z a : I → ℝ) (p : Law I) :
    ∃ (N : Matrix I I K) (σ : Equiv.Perm I),
      (∀ i j, N i j ≠ 0 → z j ≤ z (σ i)) ∧
      (N*M).det ≠ 0 ∧ (∀ i j, (N*M) i j ≠ 0 → a i ≤ a j) := by
  have hn : 0 < Fintype.card I := by
    by_contra! h
    let _inst := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have hx := p.total
    simp at hx
  let u : Law I := ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity,
    by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]⟩
  have hu : Adapted u M := ⟨hd,fun _ _ _ => le_rfl⟩
  obtain ⟨N,σ,_,h⟩ := split hu z a (by intro i j h; exact (lt_irrefl _ h).elim)
  exact ⟨N,σ,h⟩

theorem simultaneous_mean (hm : Adapted p M) (hs : Adapted p (S * (C * M)))
    (σ π : Equiv.Perm I) (z : I → ℝ)
    (hc : ∀ i j, C i j ≠ 0 → z j ≤ z (π i))
    {f : I → ℕ} (hi : Function.Injective f)
    (ht : ∀ i j, S i j ≠ 0 → f j ≤ f (σ i)) :
    p.mean (fun i => z (π (σ i))) ≤ p.mean z := by
  let P := S * (C * M)
  let A := M * P⁻¹
  let B := C.submatrix σ id
  let R := S.submatrix id σ
  have he : R * (B * A) = 1 := by
    rw [← mul_assoc,show R * B = S * C from submatrix_mul_equiv S C id σ id]
    rw [show A = M * P⁻¹ from rfl,← mul_assoc,mul_assoc S C M]
    exact mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hs.1)
  have hd : R.det ≠ 0 ∧ (B*A).det ≠ 0 := by
    rw [← mul_ne_zero_iff,← det_mul,he,det_one]
    exact one_ne_zero
  have hr : R.BlockTriangular (fun i => -(f (σ i) : ℤ)) := by
    intro i j h
    by_contra hh
    exact h.not_ge (neg_le_neg (Int.ofNat_le.mpr (ht i (σ j) hh)))
  let : Invertible R := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd.1)
  have hb : (B*A).BlockTriangular (fun i => -(f (σ i) : ℤ)) := by
    have hh := blockTriangular_inv_of_blockTriangular hr
    have hh' := congrArg (fun X => R⁻¹ * X) he
    simp only [← mul_assoc,inv_mul_of_invertible,Matrix.one_mul,Matrix.mul_one] at hh'
    rwa [hh']
  obtain ⟨g,hg,hg'⟩ := refine_order (fun i => -(f (σ i) : ℤ))
  exact order_mean (N := B) (σ := σ.trans π) (adapted_mul_inv hm hs)
    (fun i j h => hc (σ i) j h) hg (fun i j h => by
      rcases lt_trichotomy (f (σ i)) (f (σ j)) with hlt | hlt | hlt
      · exact (h (hb (neg_lt_neg (Int.ofNat_lt.mpr hlt)))).elim
      · exact le_of_eq (congrArg g (σ.injective (hi hlt)))
      · exact (hg' _ _ (neg_lt_neg (Int.ofNat_lt.mpr hlt))).le) hd.2



theorem common_split (hm : Adapted p M) (hn : Adapted p N) (z w : I → ℝ) :
    ∃ (C R S : Matrix I I K) (σ π : Equiv.Perm I),
      C * M = R * N ∧ Adapted p (S * (C * M)) ∧
      (∀ i j, C i j ≠ 0 → z j ≤ z i) ∧
      (∀ i j, R i j ≠ 0 → w j ≤ w (π i)) ∧
      (∀ i j, S i j ≠ 0 → (z j + w (π j))/2 ≤ (z (σ i) + w (π (σ i)))/2) ∧
      p.mean (fun i => Real.exp (z (σ i))) ≤ p.mean (Real.exp ∘ z) ∧
      p.mean (fun i => Real.exp (w (π (σ i)))) ≤ p.mean (Real.exp ∘ w) := by
  let D := N * M⁻¹
  obtain ⟨R,π,hr,hd,hu⟩ := split_det (adapted_mul_inv hn hm).1 w (fun i => -z i) p
  let C := R * D
  have he : C * M = R * N := by
    dsimp [C,D]
    rw [mul_assoc,mul_assoc,nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm.1),Matrix.mul_one]
  have hc : ∀ i j, C i j ≠ 0 → z j ≤ z i :=
    fun i j h => neg_le_neg_iff.mp (hu i j h)
  obtain ⟨f,hi,hf⟩ := refine_order (fun i => (z i + w (π i))/2)
  obtain ⟨S,σ,ht,hs,hs'⟩ := split_det
    (show (C*M).det ≠ 0 by rw [det_mul]; exact mul_ne_zero hd hm.1)
    (fun i => (f i : ℝ)) p.w p
  have hS : Adapted p (S * (C*M)) := ⟨hs,hs'⟩
  have hh : ∀ i j, S i j ≠ 0 → f j ≤ f (σ i) :=
    fun i j h => Nat.cast_le.mp (ht i j h)
  exact ⟨C,R,S,σ,π,he,hS,hc,hr,
    fun i j h => le_of_not_gt (fun hl => (hf _ _ hl).not_ge (hh i j h)),
    simultaneous_mean hm hS σ (Equiv.refl _) (Real.exp ∘ z)
      (fun i j h => Real.exp_le_exp.mpr (hc i j h)) hi hh,
    simultaneous_mean hn (he ▸ hS : Adapted p (S * (R*N))) σ π (Real.exp ∘ w)
      (fun i j h => Real.exp_le_exp.mpr (hr i j h)) hi hh⟩

theorem same_split (hm : Adapted p M)
    (he : C*M = S*N) (hd : (C*M).det ≠ 0) {z : I → ℝ}
    (hc : ∀ i j, C i j ≠ 0 → z j ≤ z i) (hs : ∀ i j, S i j ≠ 0 → z j ≤ z i) :
    (N*M⁻¹).BlockTriangular (fun i => -z i) := by
  rw [he,det_mul] at hd
  let : Invertible S := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hd).1)
  have ht : S.BlockTriangular (fun i => -z i) :=
    fun i j h => by by_contra hh; exact h.not_ge (neg_le_neg (hs i j hh))
  have hu : C.BlockTriangular (fun i => -z i) :=
    fun i j h => by by_contra hh; exact h.not_ge (neg_le_neg (hc i j hh))
  have hh := congrArg (fun X => S⁻¹ * X * M⁻¹) he
  simp only [← mul_assoc, inv_mul_of_invertible,Matrix.one_mul] at hh
  rw [mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm.1),Matrix.mul_one] at hh
  rw [← hh]
  exact (blockTriangular_inv_of_blockTriangular ht).mul hu

#print axioms simultaneous_mean
#print axioms common_split
#print axioms same_split
end
end SmithMixed.Flag.Joint
