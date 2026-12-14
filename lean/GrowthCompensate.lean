import GrowthExact

/-! Three independent signs isolate the original tensor and its
reference tensor, while discarding all terms with dummy channels. -/
namespace GrowthCompensate
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
local notation "M" => Matrix ι ι 𝕜

abbrev Signs := Bool × Bool × Bool

def sign (x : Bool) : 𝕜 := if x then 1 else -1

def left (A AR : M) (x : Signs) : M :=
  A + (sign x.1 * sign x.2.1 : 𝕜) • AR

def middle (B BR BF : M) (x : Signs) : M :=
  B + (sign x.1 : 𝕜) • BR + (sign x.2.2 : 𝕜) • BF

def right (C CR CF : M) (x : Signs) : M :=
  C + (sign x.2.1 : 𝕜) • CR + (sign x.1 * sign x.2.2 : 𝕜) • CF

variable (A B C AR BR CR BF CF : Matrix ι ι 𝕜)

set_option maxHeartbeats 800000 in
theorem sign_sum :
    ∑ x : Signs, term (left A AR x) (middle B BR BF x) (right C CR CF x) =
      (8 : 𝕜) • (term A B C + term AR BR CR) := by
  ext ⟨i,j,k⟩ ⟨l,m,p⟩
  simp only [Matrix.sum_apply,term_apply,Signs,Fintype.sum_prod_type,Fintype.sum_bool,left,
    middle,right,sign,Bool.false_eq_true,ite_true,ite_false,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Exact averaging with one residual product. No support, norm or
conditioning hypotheses are needed for the filtering identity itself. -/
theorem compensate :
    term A B C =
      (∑ x : Signs, term ((8 : 𝕜)⁻¹ • left A AR x) (middle B BR BF x) (right C CR CF x)) +
        term (-AR) BR CR := by
  have he (D E F : M) (w : 𝕜) : term (w • D) E F = w • term D E F := by
    ext ⟨i,j,k⟩ ⟨l,m,p⟩
    simp only [term_apply, Matrix.smul_apply, smul_eq_mul,mul_assoc]
  have hn : term (-AR) BR CR = -term AR BR CR := by
    simpa using he AR BR CR (-1)
  simp_rw [he]
  rw [← Finset.smul_sum, sign_sum A B C AR BR CR BF CF,inv_smul_smul₀ (by norm_num : (8:𝕜) ≠ 0),
    hn,add_neg_cancel_right]

/-- Passing the two pieces of the first factor to the sixteen product
labels leaves the same residual reference term. -/
theorem split_compensate (X : Signs → Bool → M)
    (hx : ∀ x, X x true + X x false = left A AR x) :
    term A B C =
      (∑ t : Signs × Bool, term ((8 : 𝕜)⁻¹ • X t.1 t.2)
        (middle B BR BF t.1) (right C CR CF t.1)) + term (-AR) BR CR := by
  conv_rhs => lhs; rw [Fintype.sum_prod_type]
  rw [compensate A B C AR BR CR BF CF]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool, ← hx x,smul_add]
  ext ⟨i,j,k⟩ ⟨l,m,p⟩
  simp only [term_apply,Matrix.add_apply,add_mul]

/-- The sixteen averaged terms cost at most 64 times the input norm
product under the three blockwise estimates. The residual is separate. -/
theorem split_growth [Fintype ι] [DecidableEq ι] (X : Signs → Bool → M) {a b c : ℝ}
    (hx : ∀ x, ‖X x true‖ + ‖X x false‖ ≤ 4 * a)
    (hb : ∀ x, ‖middle B BR BF x‖ ≤ 4 * b)
    (hc : ∀ x, ‖right C CR CF x‖ ≤ 4 * c) :
    (∑ t : Signs × Bool, growth ((8 : 𝕜)⁻¹ • X t.1 t.2)
      (middle B BR BF t.1) (right C CR CF t.1)) ≤ 64 * (a * b * c) := by
  have hn : ‖(8 : 𝕜)‖ = 8 := by
    simp
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _x : Signs, (8 : ℝ)⁻¹ * (4*a) * (4*b) * (4*c) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Fintype.sum_bool]
      simp only [growth,norm_smul,norm_inv,hn]
      rw [← add_mul,← add_mul,← mul_add]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hx x) (by norm_num)) (hb x)
          (norm_nonneg _) (mul_nonneg (by norm_num)
            ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hx x))))
        (hc x) (norm_nonneg _) (mul_nonneg
          (mul_nonneg (by norm_num)
            ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hx x)))
          ((norm_nonneg _).trans (hb x)))
    _ = _ := by
      simp only [sum_const,card_univ,Signs,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
      ring

#print axioms split_growth
#print axioms sign_sum
#print axioms compensate
#print axioms split_compensate
end
end GrowthCompensate
