import GrowthSpreadNextTests

/-! The contribution of a subset of projected terms factors through
the original coefficient and dual-product spaces. -/
namespace GrowthSpreadNext
open Matrix GrowthTurn GrowthExact GrowthDual GrowthRepair Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (A B C : τ → Matrix ι ι 𝕜) (P : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "n" => (Fintype.card ι : ℝ)
local notation "γ" => (∑ t, weights A B C t)
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜

def primal (J : Finset τ) : Matrix (ι × ι) J 𝕜 := Matrix.of fun ij t => A t ij.1 ij.2

def dual (J : Finset τ) : Matrix J (ι × ι) 𝕜 := Matrix.of fun t ij => (B t*C t) ij.2 ij.1

def part (J : Finset τ) := P * primal A J * dual B C J

def test (J : Finset τ) : Matrix τ (ι × ι) 𝕜 := Matrix.of fun t ij =>
  if t ∈ J then (Real.sqrt (weights A B C t) : 𝕜) *
    (unitFactor (B t)*unitFactor (C t)) ij.2 ij.1 else 0

omit [Fintype τ] [DecidableEq τ] [DecidableEq ι] in
theorem part_trace (J : Finset τ) :
    RCLike.re (part A B C P J).trace =
      ∑ t ∈ J, RCLike.re (cycle (projected A P) B C t).trace := by
  rw [part,trace_mul_comm,Matrix.trace, map_sum,← Finset.sum_attach J]
  refine sum_congr rfl fun t _ => ?_
  simp only [diag_apply, Matrix.mul_apply,primal,dual,Matrix.of_apply,cycle,
    Matrix.trace, projected,applyP]
  rw [Fintype.sum_prod_type, sum_comm]

omit [Fintype τ] in
theorem test_entry (J : Finset τ) (ij kl : ι × ι) (t : τ) :
    factors A B C ij t * test A B C J t kl =
      if t ∈ J then A t ij.1 ij.2 * (B t*C t) kl.2 kl.1 else 0 := by
  simp only [test,Matrix.of_apply,factors,GrowthFrame.X]
  split
  · have hg : (Real.sqrt (weights A B C t) : 𝕜)^2 = weights A B C t := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt (weights_nonneg _ _ _ _)]
    rw [mul_mul_mul_comm,← sq,hg,weights,growth,RCLike.ofReal_mul,RCLike.ofReal_mul,
      Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    conv_rhs =>
      rw [← restore (A t) ij.1 ij.2,← restore (B t) kl.2 k,← restore (C t) k kl.1]
    ring
  · rw [mul_zero]

theorem frame_part (J : Finset τ) :
    part A B C P J = P * factors A B C * test A B C J := by
  suffices primal A J * dual B C J = factors A B C * test A B C J by
    rw [part,Matrix.mul_assoc,Matrix.mul_assoc,this]
  ext ij kl
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp_rw [test_entry]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_attach J]
  rfl

theorem unit_le (A : Matrix ι ι 𝕜) : ‖unitFactor A‖ ≤ 1 := by
  by_cases ha : A = 0
  · simp [ha,unitFactor]
  · exact (unit_norm _ ha).le

theorem test_bound (J : Finset τ) : ‖test A B C J‖^2 ≤ γ := by
  rw [GrowthAlignment.rowSquare]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t ∈ J
  · have hh : ‖unitFactor (B t)*unitFactor (C t)‖ ≤ 1 :=
      (Matrix.frobenius_norm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unit_le _)).trans (unit_le _))
    simp only [test,Matrix.of_apply,ht,ite_true,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,
      Real.sq_sqrt (weights_nonneg _ _ _ _),← mul_sum]
    rw [Fintype.sum_prod_type,sum_comm,← GrowthAlignment.rowSquare (unitFactor (B t)*unitFactor (C t))]
    exact mul_le_of_le_one_right (weights_nonneg _ _ _ t) (pow_le_one₀ (norm_nonneg _) hh)
  · simpa [test,ht] using weights_nonneg A B C t

theorem part_bound {k : ℝ} (hk : 0 ≤ k)
    (hp : GrowthLow.Cap k (P * factors A B C)) (J : Finset τ) :
    ‖part A B C P J‖^2 ≤ k*γ := by
  rw [frame_part]
  exact (GrowthLow.leftAction hk hp _).trans (mul_le_mul_of_nonneg_left (test_bound _ _ _ J) hk)

omit [DecidableEq τ] in
theorem choose_projector (hn : 0 < n) :
    ∃ P : U, Pᴴ=P ∧ P*P=P ∧ 3*n^2/4 ≤ RCLike.re P.trace ∧
      GrowthLow.Cap (4*γ/n^2) (P*factors A B C) := by
  let X := factors A B C
  have he : RCLike.re (X*Xᴴ).trace = γ := by
    rw [trace_mul_comm,Matrix.trace]
    simp only [X,diag_apply,gram_diagonal,map_sum,RCLike.ofReal_re]
  have hg : 0 ≤ γ := sum_nonneg fun t _ => weights_nonneg _ _ _ _
  have ht : RCLike.re (X*Xᴴ).trace ≤ 4*γ/n^2 * (n^2/4) := by
    rw [he]; apply le_of_eq; field_simp
  obtain ⟨Q,hq,hi,htr,hp⟩ := GrowthSpectral.cutoff
    (Matrix.posSemidef_self_mul_conjTranspose X) _ _ (by positivity) (by positivity) ht
  refine ⟨Q,hq,hi,?_,?_⟩
  · rw [trace_sub,trace_one,map_sub,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul] at htr
    linarith only [htr]
  · unfold GrowthLow.Cap
    rw [conjTranspose_mul,hq,← Matrix.mul_assoc,Matrix.mul_assoc Q]
    exact hp

#print axioms choose_projector
#print axioms part_bound
#print axioms part_trace
end
end GrowthSpreadNext
