import GrowthOrbitBlock
import GrowthMubDefs

/-! A cyclic coefficient list of outer products is a sum of projectors.
Testing a unit vector on the first wire weights the remaining projectors
by transition probabilities. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)

def leg (x y : K → ℂ) := vecMulVec x (fun i => star (y i))
def proj (x : K → ℂ) := leg x x

theorem leg_unit (x y : K → ℂ) (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1) :
    ‖leg x y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [GrowthAlignment.rowSquare,leg,vecMulVec,mul_pow,← Finset.mul_sum,hy,hx]

theorem proj_trace (x : K → ℂ) (hx : ∑ i, ‖x i‖^2 = 1) : (proj x).trace = 1 := by
  rw [← Complex.ofReal_one,← hx]
  simp [proj,leg,vecMulVec,trace,RCLike.star_def,RCLike.mul_conj]

omit [Fintype K] in
theorem triple (x y z : K → ℂ) :
    term (leg x y) (leg y z) (leg z x) = proj x ⊗ₖ (proj y ⊗ₖ proj z) := by
  ext ⟨i,j,k⟩ ⟨l,r,s⟩
  simp only [term_apply,leg,proj,kronecker_apply,vecMulVec_apply]
  ring

theorem sandwich {I : Type} (x u : K → ℂ) (P : Matrix I I ℂ) :
    (of fun a b => ∑ i, ∑ j, star (u i) * (proj x ⊗ₖ P) (i,a) (j,b) * u j) =
      (transition u x:ℂ) • P := by
  let c := ∑ i, star (u i) * x i
  have he : (transition u x:ℂ) = c * star c := by
    change ((‖c‖^2:ℝ):ℂ) = _
    rw [RCLike.star_def,RCLike.mul_conj]; exact Complex.ofReal_pow _ _
  rw [he]
  ext a b
  simp only [c,proj,leg,Matrix.smul_apply,smul_eq_mul,of_apply,kroneckerMap_apply,
    vecMulVec_apply,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem overlap (x y : K → ℂ) :
    (proj x * (proj y)ᴴ).trace = (transition x y : ℂ) := by
  let c := ∑ i, star (x i) * y i
  have he : (transition x y:ℂ) = star c * c := by
    change ((‖c‖^2:ℝ):ℂ) = _
    rw [RCLike.star_def,RCLike.conj_mul]; exact Complex.ofReal_pow _ _
  rw [he]
  simp only [proj,leg,vecMulVec_apply,conjTranspose_apply,Matrix.trace,diag_apply,
    Matrix.mul_apply,c,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

#print axioms triple
#print axioms sandwich
#print axioms overlap
end
end GrowthOrbit
