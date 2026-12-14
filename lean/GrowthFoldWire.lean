import GrowthFold

/-! A shared one-dimensional projection on the middle wire. Matching
the projections leaves a quadratic, rather than linear, error in BC. -/
namespace GrowthFold
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "V" => Matrix Unit ι 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card τ : ℝ)

theorem common (A B C : M) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1) :
    let d := 1 - RCLike.re (A*(B*C)).trace
    ∃ r : V, ‖r‖ = 1 ∧
      let P := rᴴ*r
      ‖C - P*C‖^2 ≤ 2*d ∧ ‖B - B*P‖^2 ≤ 8*d ∧
      ‖B*C - B*P*(P*C)‖ ≤ 4*d := by
  intro d
  have he : ‖B-(C*A)ᴴ‖^2 ≤ 2*d := by
    have h := defect B C A hb hc ha
    rw [trace_mul_cycle'] at h
    exact h
  obtain ⟨r,hr,h⟩ := alignmentRow C A B hc ha hb
  rw [trace_mul_cycle',trace_mul_cycle'] at h
  let P := rᴴ*r
  obtain ⟨hs,hi,_⟩ := rowProjection r hr
  change Pᴴ=P at hs
  change P*P=P at hi
  change ‖C-P*C‖^2 ≤ 2*d at h
  have hB : ‖B-B*P‖^2 ≤ 8*d := by
    let T := Bᴴ-C*A
    have ht : ‖T-P*T‖^2 ≤ 2*d := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (GrowthCut.contract P T hs hi).2 2).trans ?_
      rw [← frobenius_norm_conjTranspose T,show T=Bᴴ-C*A from rfl,conjTranspose_sub,
        conjTranspose_conjTranspose]
      exact he
    have hu : ‖(C-P*C)*A‖^2 ≤ 2*d := by
      have hh := frobenius_norm_mul (C-P*C) A
      rw [ha,mul_one] at hh
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans h
    have hz : T-P*T+(C-P*C)*A = (B-B*P)ᴴ := by
      unfold T
      rw [conjTranspose_sub,conjTranspose_mul,hs,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_assoc P C A]
      abel
    have hh := norm_add_le (T-P*T) ((C-P*C)*A)
    rw [hz,frobenius_norm_conjTranspose] at hh
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    nlinarith only [ht,hu,sq_nonneg (‖T-P*T‖-‖(C-P*C)*A‖)]
  refine ⟨r,hr,h,hB,?_⟩
  have hh : B*C-B*P*(P*C) = (B-B*P)*(C-P*C) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc B P C,
      ← Matrix.mul_assoc (B*P) P C,Matrix.mul_assoc B P P,hi]
    abel
  change ‖B*C-B*P*(P*C)‖ ≤ _
  rw [hh]
  refine (frobenius_norm_mul _ _).trans ?_
  nlinarith only [h,hB,sq_nonneg (‖B-B*P‖-2*‖C-P*C‖)]

#print axioms common

end
end GrowthFold
