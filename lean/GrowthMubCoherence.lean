import GrowthMubBessel
import GrowthMubFrame

/-! Every pair of distinct translated chirp labels has small overlap on an
off-diagonal leg, provided the translation difference separates shift indices. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)

omit [Field K] [DecidableEq K] in
theorem leg_overlap (x y u v : K → ℂ) :
    ‖((leg x y)ᴴ * leg u v).trace‖^2 = transition x u * transition y v := by
  have he : ((leg x y)ᴴ * leg u v).trace =
      star (∑ i, star (y i) * v i) * (∑ j, star (x j) * u j) := by
    simp only [leg,vecMulVec_apply,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
      star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he,norm_mul,norm_star,mul_pow,mul_comm]
  rfl

omit [DecidableEq K] in
theorem leg_diag (a b : K × K) (i : K) :
    ‖leg (chirp χ a) (chirp χ b) i i‖ = 1/n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [leg,vecMulVec_apply,norm_mul,norm_star,mul_pow,size,size,sq]

omit [DecidableEq K] in
theorem diag_overlap (a b c d : K × K) :
    ‖∑ i, star (leg (chirp χ a) (chirp χ b) i i) * leg (chirp χ c) (chirp χ d) i i‖ ≤
      1/n := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_star,leg_diag,sum_const,card_univ,nsmul_eq_mul]
  have hn := card_pos (K:=K)
  field_simp
  exact le_rfl

variable {J : Type} [Fintype J] (X Y : J → K)
local notation "f" => family (chirp χ)
local notation "D" => J × K × K

include hχ h in
omit [Fintype J] in
theorem off_coherence (hi : Function.Injective (fun j => X j - Y j)) (t s : D) (hne : t ≠ s) :
    ‖((off (leg (f X t) (f Y t)))ᴴ * off (leg (f X s) (f Y s))).trace‖ ≤ 2/n := by
  classical
  have hc : ‖((leg (f X t) (f Y t))ᴴ * leg (f X s) (f Y s)).trace‖ ≤ 1/n := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [leg_overlap]
    have hq := GrowthOrbit.cross X Y (frame χ hχ h) hi t s
    rw [ite_eq_right hne,zero_add] at hq
    refine hq.trans ?_
    split
    · exact sq_nonneg _
    · exact le_rfl
  rw [off_trace_sub,show (2:ℝ)/n = 1/n + 1/n by ring]
  exact (norm_sub_le _ _).trans (add_le_add hc (diag_overlap χ _ _ _ _))

#print axioms off_coherence
end
end GrowthMub
