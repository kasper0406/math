import GrowthFoldClip
import GrowthFoldWire

/-! The projected exact tensor is an orthogonal projector. The change
in its trace is bounded by the summed errors of the matrix products BC. -/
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

theorem residual_norm (P : U) (hp : Pᴴ=P) (hi : P*P=P) (T : Table ι 𝕜) :
    let F := fold (P*T)
    let J := P ⊗ₖ (1 : M)
    ‖F-J‖^2 = ‖F‖^2 + n*RCLike.re P.trace - 2*RCLike.re F.trace := by
  intro F J
  have ha : Jᴴ=J := by unfold J; rw [conjTranspose_kronecker,hp,conjTranspose_one]
  have hb : J*J=J := by unfold J; rw [← mul_kronecker_mul,hi,Matrix.one_mul]
  have he : J*F=F := by
    change J*fold (P*T) = fold (P*T)
    rw [left]
    change J*(J*fold T) = J*fold T
    rw [← Matrix.mul_assoc,hb]
  have ht : ‖J‖^2 = n*RCLike.re P.trace := by
    rw [GrowthSpan.projection_norm_sq _ ha hb]
    unfold J
    rw [trace_kronecker,trace_one,mul_comm,← RCLike.ofReal_natCast,RCLike.re_ofReal_mul]
  rw [rect_diff,ha,trace_mul_comm,he,ht]

theorem trace_bound (P : U) (hp : Pᴴ=P) (hi : P*P=P) :
    n*RCLike.re P.trace ≤ n^3 := by
  have h := proj_contract P hp hi (1 : U)
  rw [Matrix.mul_one,GrowthSpan.projection_norm_sq _ hp hi,
    GrowthSpan.projection_norm_sq _ (conjTranspose_one) (Matrix.one_mul _),trace_one,
    RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

variable (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
local notation "D" => ((∑ t, g t) - n^3)

include hg ha hid in
theorem trace_error (P : U) (hp : Pᴴ=P) (hi : P*P=P)
    (b c : τ → Matrix ι ι 𝕜)
    (he : ∀ t, ‖B t*C t-b t*c t‖ ≤ 4*(1-RCLike.re (A t*(B t*C t)).trace)) :
    |n*RCLike.re P.trace-RCLike.re (fold (P*pack A b c g)).trace| ≤ 4*D := by
  have hT : RCLike.re (fold (P*pack A B C g)).trace = n*RCLike.re P.trace := by
    rw [left,exact_fold A B C g hg hid,Matrix.mul_one,trace_kronecker,trace_one,
      mul_comm,← RCLike.ofReal_natCast,RCLike.re_ofReal_mul]
  rw [← hT,trace A B C g hg,trace A b c g hg,← sumDeficit A B C g hid,
    ← map_sub,← sum_sub_distrib,map_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [← mul_sub,← trace_sub,← Matrix.mul_sub,RCLike.re_ofReal_mul,abs_mul,
    abs_of_nonneg (hg _),mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hg t)
  have hk : ‖apply P (A t)‖ ≤ 1 :=
    (GrowthSpreadNext.contract P hp hi _).trans_eq (ha t)
  have hv := GrowthCut.trace_bound (apply P (A t)) (B t*C t-b t*c t)
  have hw := GrowthCut.trace_bound (-(apply P (A t))) (B t*C t-b t*c t)
  rw [Matrix.neg_mul,trace_neg,map_neg,norm_neg] at hw
  exact (abs_le.mpr ⟨neg_le.mp hw,hv⟩).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hk).trans (he t))

#print axioms residual_norm
#print axioms trace_error

end
end GrowthFold
