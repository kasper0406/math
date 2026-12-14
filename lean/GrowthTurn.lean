import GrowthSpread

/-! A partial transpose on a single wire leaves the target identity
unchanged and makes only the first coefficient factor cross the cut.
Apply cyclically for the analogous inequalities on the other factors. -/
namespace GrowthTurn
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype σ]
local notation "M" => Matrix ι ι 𝕜
local notation "V" => Matrix Unit ι 𝕜
local notation "W" => Matrix (ι × ι × ι) Unit 𝕜

def outer (u v : V) : M := Matrix.of fun i j => u () i * v () j

def left (A B : M) (u : V) : W :=
  (‖A‖ : 𝕜) • Matrix.of fun z _ => u () z.1 * B z.2.1 z.2.2

def right (C : M) (v : V) : W :=
  Matrix.of fun z _ => star (v () z.2.1 * C z.2.2 z.1)

omit [Fintype ι] [DecidableEq ι] in
theorem outer_entry (u v : V) (i j : ι) : outer u v i j = u () i * v () j := rfl

theorem left_norm (A B : M) (u : V) : ‖left A B u‖ = ‖A‖ * (‖u‖ * ‖B‖) := by
  rw [left,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [GrowthAlignment.rowSquare,Fintype.sum_prod_type,Fintype.sum_unique,
    Matrix.of_apply,mul_pow,norm_mul,← Finset.mul_sum,← Finset.sum_mul]

theorem right_norm (C : M) (v : V) : ‖right C v‖ = ‖v‖ * ‖C‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [right,GrowthAlignment.rowSquare,Fintype.sum_prod_type,Fintype.sum_unique,
    Matrix.of_apply,mul_pow,norm_star,norm_mul]
  rw [sum_comm]
  apply Eq.trans _ (Finset.sum_mul _ _ _).symm
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum]

theorem mass (A B C : M) (u v : V) :
    ‖left A B u‖ * ‖right C v‖ = growth A B C * (‖u‖*‖v‖) := by
  rw [left_norm,right_norm,growth]
  ring

theorem entry (A B C : M) (u v : V) (i j k l m n : ι) :
    (left A B u * (right C v)ᴴ) (i,j,k) (l,m,n) =
      (‖A‖ : 𝕜) * outer u v i m * (B j k * C n l) := by
  simp only [Matrix.mul_apply,Fintype.sum_unique,left,right,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply,conjTranspose_apply,star_star,outer_entry]
  ring

theorem signed_mass (A B C : M) (u v : V) :
    RCLike.re (left A B u * (right C v)ᴴ).trace =
      ‖A‖ * RCLike.re (outer u v * (B*C)).trace := by
  have he : (left A B u * (right C v)ᴴ).trace =
      (‖A‖ : 𝕜) * (term (outer u v) B C).trace := by
    simp only [Matrix.trace,Fintype.sum_prod_type,diag_apply,entry,term_apply,
      Finset.mul_sum,mul_assoc]
  rw [he,term_trace,RCLike.re_ofReal_mul]

theorem restore (A : M) (i j : ι) : (‖A‖ : 𝕜) * unitFactor A i j = A i j := by
  by_cases h : A = 0
  · simp [h]
  rw [unitFactor,Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)

variable (A B C : τ → Matrix ι ι 𝕜) (u v : τ → σ → Matrix Unit ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hu : ∀ t i j, unitFactor (A t) i j = ∑ a, outer (u t a) (v t a) i j)
include hid hu

theorem resolution :
    ∑ p : τ × σ, left (A p.1) (B p.1) (u p.1 p.2) * (right (C p.1) (v p.1 p.2))ᴴ = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  have he := congrArg (fun Z => Z (i,j,n) (l,m,k)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,entry,← Finset.sum_mul,
    ← Finset.mul_sum,← hu,restore,Matrix.one_apply,Prod.mk.injEq]
  rw [he]
  split_ifs <;> grind

/-- Each rank-one component has its own cap. The signed contribution
and singular mass both enter before applying the cap. -/
theorem signed :
    (Fintype.card ι : ℝ)^3 ≤ ∑ t, ∑ a, min 1
      ((weights A B C t * (‖u t a‖*‖v t a‖) +
        ‖A t‖ * RCLike.re (outer (u t a) (v t a) * (B t*C t)).trace) / 2) := by
  have h := GrowthSpread.signed_clip _ _ (resolution A B C u v hid hu)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mass,signed_mass] at h
  unfold weights
  exact le_trans (le_of_eq (by ring)) h

theorem clipped :
    (Fintype.card ι : ℝ)^3 ≤ ∑ t, ∑ a, min 1
      (weights A B C t * (‖u t a‖*‖v t a‖)) := by
  have h := GrowthSpread.clip _ _ (resolution A B C u v hid hu)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mass] at h
  unfold weights
  exact le_trans (le_of_eq (by ring)) h

/-- Taking square roots before summing within a term and squaring
afterwards gives the Schatten 1/2 bound for a singular expansion. -/
theorem spread :
    (Fintype.card ι : ℝ)^6 ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) * ∑ t, (∑ a, Real.sqrt (‖u t a‖*‖v t a‖))^2 := by
  have h : (Fintype.card ι : ℝ)^3 ≤ ∑ t, Real.sqrt (weights A B C t) *
      ∑ a, Real.sqrt (‖u t a‖*‖v t a‖) := by
    refine (clipped A B C u v hid hu).trans (sum_le_sum fun t _ => ?_)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    have hg := weights_nonneg A B C t
    rw [← Real.sqrt_mul hg]
    generalize weights A B C t * (‖u t a‖*‖v t a‖) = x
    rcases le_total x 1 with hx|hx
    · rw [min_eq_right hx]
      rcases le_total x 0 with hz|hz
      · exact hz.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (by nlinarith)
    · rw [min_eq_left hx]
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun t => Real.sqrt (weights A B C t))
    (fun t => ∑ a, Real.sqrt (‖u t a‖*‖v t a‖))
  simp only [Real.sq_sqrt (weights_nonneg A B C _)] at hc
  rw [show 6=3*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans hc

#print axioms signed
#print axioms clipped
#print axioms spread
end
end GrowthTurn
