import GrowthCircuitPick
import GrowthCommon

/-! Simultaneous entrywise flattening by three orthogonal coordinate
changes preserving the multiplication tensor exactly. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
local notation "M" => Matrix H H ℝ
variable {D : Matrix H H ℝ} {d : ℝ}

def Thin (U X : M) (q : ℝ) : Prop :=
  ∀ i j, (U * X) i j ^ 2 ≤ q * ∑ k, X k j ^ 2

theorem thin_two (U V X : M) (q : ℝ) (hq : 0 ≤ q)
    (hu : Thin U X q) (hv : Thin V (U*X)ᵀ q) (i j : H) :
    |(U * X * Vᵀ) i j| ≤ q * ‖X‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← transpose_transpose (U * X * Vᵀ),transpose_mul,transpose_transpose,
    transpose_apply]
  apply (hv j i).trans
  simp only [transpose_apply]
  rw [sq q,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq
  apply (sum_le_sum (fun k _ => hu i k)).trans
  rw [← mul_sum,GrowthAlignment.rowSquare,sum_comm]
  simp [Real.norm_eq_abs]

theorem pair (hd : Flat D d) (X Y : A → M)
    (p : ℕ) (hp : 0 < p) (L : ℝ) (hL : 0 ≤ L)
    (ht : Fintype.card ((A ⊕ A) × H × H) * moment p < L^p) :
    ∃ U : M, U * Uᵀ = 1 ∧ (∀ t, Thin U (X t) (L*d)) ∧ ∀ t, Thin U (Y t) (L*d) := by
  obtain ⟨U,hu,h⟩ := spread hd (Sum.elim X Y) p hp L hL ht
  exact ⟨U,hu,fun t => h (.inl t),fun t => h (.inr t)⟩

theorem rotate (X Y Z : A → M) (U V W : M) (hu : U*Uᵀ=1) (hv : V*Vᵀ=1) (hw : W*Wᵀ=1)
    (hid : ∑ t, term (X t) (Y t) (Z t) = 1) :
    ∑ t, term (U * X t * Vᵀ) (V * Y t * Wᵀ) (W * Z t * Uᵀ) = 1 := by
  have he (t : A) : term (U * X t * Vᵀ) (V * Y t * Wᵀ) (W * Z t * Uᵀ) =
      (U ⊗ₖ (V ⊗ₖ W)) * term (X t) (Y t) (Z t) * (Uᵀ ⊗ₖ (Vᵀ ⊗ₖ Wᵀ)) := by
    rw [term_act,GrowthGauge.right_action]
  simp only [he,← Finset.sum_mul,← Finset.mul_sum,hid,
    Matrix.mul_one,← mul_kronecker_mul,hu,hv,hw,one_kronecker_one]

/-- Every formula admits another with the same product count and
entrywise bounds relative to each original Frobenius norm. -/
theorem flatten (hd : Flat D d) (hd0 : 0 ≤ d) (X Y Z : A → M)
    (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (p : ℕ) (hp : 0 < p) (L : ℝ) (hL : 0 ≤ L)
    (ht : Fintype.card ((A ⊕ A) × H × H) * moment p < L^p) :
    ∃ X' Y' Z' : A → M, (∑ t, term (X' t) (Y' t) (Z' t) = 1) ∧
      (∀ t i j, |X' t i j| ≤ L*d * ‖X t‖) ∧
      (∀ t i j, |Y' t i j| ≤ L*d * ‖Y t‖) ∧
      (∀ t i j, |Z' t i j| ≤ L*d * ‖Z t‖) := by
  obtain ⟨U,hu,ha,hc⟩ := pair hd X (fun t => (Z t)ᵀ) p hp L hL ht
  obtain ⟨V,hv,hb,ha'⟩ := pair hd Y (fun t => (U*X t)ᵀ) p hp L hL ht
  obtain ⟨W,hw,hc',hb'⟩ := pair hd (fun t => (U*(Z t)ᵀ)ᵀ) (fun t => (V*Y t)ᵀ) p hp L hL ht
  refine ⟨_,_,_,rotate X Y Z U V W hu hv hw hid,
    fun t => thin_two _ _ _ _ (mul_nonneg hL hd0) (ha t) (ha' t),
    fun t => thin_two _ _ _ _ (mul_nonneg hL hd0) (hb t) (hb' t),?_⟩
  intro t i j
  have he := thin_two _ _ _ _ (mul_nonneg hL hd0) (hc t) (hc' t) j i
  rw [← transpose_apply (U * (Z t)ᵀ * Wᵀ) i j,transpose_mul,transpose_mul,
    transpose_transpose,transpose_transpose,← Matrix.mul_assoc,
    Matrix.frobenius_norm_transpose] at he
  exact he

#print axioms flatten
end
end GrowthCircuit
