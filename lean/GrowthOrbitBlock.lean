import GrowthSpreadNextRank

/-! Quadratic tests of the first wire in the cyclic coefficient table. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ

def block (F : M) (u : K → ℂ) : L :=
  of fun a b => ∑ i, ∑ j, star (u i) * F (i,a) (j,b) * u j

omit [DecidableEq K] in
theorem block_sub (F G : M) (u : K → ℂ) :
    block (F-G) u = block F u - block G u := by
  ext
  simp [block,mul_sub,sub_mul,sum_sub_distrib]

theorem block_one (u : K → ℂ) : block 1 u = ((∑ i, ‖u i‖^2 : ℝ):ℂ) • (1:L) := by
  ext a b
  simp only [block,of_apply,Matrix.one_apply,Prod.mk.injEq,Matrix.smul_apply,smul_eq_mul]
  by_cases he : a = b
  · subst b
    simp [RCLike.star_def,RCLike.conj_mul]
  · simp [he]

theorem distance {I : Type} [Fintype I] [DecidableEq I] {F : Matrix I I ℂ}
    (ht : F.trace = (Fintype.card I:ℂ)) :
    ‖F-1‖^2 = ‖F‖^2 - Fintype.card I := by
  have he := congrArg RCLike.re (GrowthExact.square_trace (F-1))
  rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub, GrowthExact.square_trace,
    one_mul,one_mul,mul_one,trace_conjTranspose,ht,trace_one] at he
  simp [-Complex.ofReal_pow] at he
  linarith

theorem global_error (F : M) (ht : F.trace = (Fintype.card K:ℂ)^3) :
    (Fintype.card K:ℝ)^6 ≤ F.rank * (‖F-1‖^2 + (Fintype.card K:ℝ)^3) := by
  have hc : F.trace = (Fintype.card (K × K × K):ℂ) := by
    rw [ht];simp [pow_succ,mul_assoc]
  have h := GrowthSpreadNext.trace_rank F
    (by positivity : 0 ≤ (Fintype.card K:ℝ)^3) (by rw [ht,← Complex.ofReal_natCast,← Complex.ofReal_pow];simp only [RCLike.re_to_complex, Complex.ofReal_re, le_refl])
  rw [distance hc,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  convert h using 1 <;> ring

#print axioms block_one
#print axioms global_error
end
end GrowthOrbit
