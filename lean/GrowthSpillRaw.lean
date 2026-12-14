import GrowthSpillMain

/-! No normalization or nonvanishing hypothesis on the exact formula. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

theorem scale_small (D : M) (d z : ℝ) (he : Small d D) :
    Small (z*d) ((z:𝕜) • D) := by
  have hh := Matrix.PosSemidef.smul he
    (RCLike.ofReal_nonneg.mpr (sq_nonneg z) : 0 ≤ ((z^2:ℝ):𝕜))
  rw [Small,conjTranspose_smul,RCLike.star_def,RCLike.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_pow,RCLike.ofReal_mul,← smul_smul]
  simpa only [smul_sub,RCLike.ofReal_mul,sq] using hh

omit [DecidableEq ι] in
theorem rank_scale (D : M) (z : 𝕜) : (z • D).rank ≤ D.rank := by
  by_cases h : z = 0
  · simp [h]
  exact (rank_smul_of_mem_nonZeroDivisors D (mem_nonZeroDivisors_of_ne_zero h)).le

theorem restore_term (A B C : M) :
    term (unitFactor A) (unitFactor B) ((growth A B C : 𝕜) • unitFactor C) = term A B C := by
  ext ⟨i,j,k⟩ ⟨l,m,p⟩ : 1
  rw [term_apply,term_apply,Matrix.smul_apply,smul_eq_mul,growth,RCLike.ofReal_mul,
    RCLike.ofReal_mul]
  conv_rhs =>
    rw [← GrowthTurn.restore A,← GrowthTurn.restore B,← GrowthTurn.restore C]
  ring

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (D : τ → Matrix ι ι 𝕜) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (he : ∀ t, Small (d t) (unitFactor (C t) - D t))

local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "E" => (∑ t, g t * d t)
local notation "m" => (∑ t, (Matrix.rank (D t):ℝ))

include hid hd he in
theorem raw (k : ℝ) (hk : 0 < k) : n^3 ≤ E + 2*n*(E/k) + (1+k)*m := by
  let S := fun t => (g t : 𝕜) • unitFactor (C t)
  let T := fun t => (g t : 𝕜) • D t
  have h : ∑ t, term (unitFactor (A t)) (unitFactor (B t)) (S t) = 1 := by
    simp only [S,restore_term,hid]
  have hu (t) : Small (g t*d t) (S t-T t) := by
    unfold S T
    rw [← smul_sub]
    exact scale_small _ _ _ (he t)
  apply (basic (fun t => unitFactor (A t)) (fun t => unitFactor (B t)) S h T
    (fun t => g t*d t) (fun t => mul_nonneg (by unfold growth; positivity) (hd t))
    hu (fun t => unit_le _) (fun t => unit_le _) hk).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum
    fun t _ => Nat.cast_le.mpr (rank_scale (D t) _)) (by positivity))

include hid hd he in
theorem bound (hn : 0 < n) :
    (max 0 (n^3-m-E))^2 ≤ 8*n*E*m :=
  tradeoff hn (by positivity) (sum_nonneg fun t _ =>
    mul_nonneg (by unfold growth; positivity) (hd t)) (raw A B C hid D d hd he)

#print axioms raw
#print axioms bound

end
end GrowthSpill
