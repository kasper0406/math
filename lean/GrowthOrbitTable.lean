import GrowthOrbitProject
import GrowthSpillRank

/-! Growth, rank and trace of a list assembled from triples of unit vectors. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)

variable (w : ℝ) (x y z : T → K → ℂ)

def table := ∑ t, term ((w:ℂ) • leg (x t) (y t)) (leg (y t) (z t)) (leg (z t) (x t))

omit [Fintype K] in
theorem expand :
    table w x y z = ∑ t, (w:ℂ) • (proj (x t) ⊗ₖ (proj (y t) ⊗ₖ proj (z t))) := by
  refine sum_congr rfl fun t _ => ?_
  rw [← triple]
  ext ⟨i,j,k⟩ ⟨l,r,s⟩
  simp only [Matrix.smul_apply,term_apply,smul_eq_mul,mul_assoc]

theorem rank [DecidableEq K] : (table w x y z).rank ≤ Fintype.card T := by
  rw [expand]
  refine (GrowthSpill.rank_sum _ _).trans ?_
  suffices ∀ t, ((w:ℂ) • (proj (x t) ⊗ₖ (proj (y t) ⊗ₖ proj (z t)))).rank ≤ 1 by
    simpa using sum_le_sum (s:=univ) (fun t _ => this t)
  intro t
  let f (i : K × K × K) := x t i.1 * y t i.2.1 * z t i.2.2
  have he : (w:ℂ) • (proj (x t) ⊗ₖ (proj (y t) ⊗ₖ proj (z t))) =
      vecMulVec (fun i => (w:ℂ) * f i) (fun i => star (f i)) := by
    ext ⟨i,j,k⟩ ⟨l,r,s⟩
    simp only [proj,leg,vecMulVec_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,f,star_mul]
    ring
  rw [he]
  exact rank_vecMulVec_le _ _

theorem size [DecidableEq K] (hw : 0 ≤ w) (hx : ∀ t, ∑ i, ‖x t i‖^2 = 1)
    (hy : ∀ t, ∑ i, ‖y t i‖^2 = 1) (hz : ∀ t, ∑ i, ‖z t i‖^2 = 1) :
    (∑ t, growth ((w:ℂ) • leg (x t) (y t)) (leg (y t) (z t)) (leg (z t) (x t))) =
      Fintype.card T * w ∧ (table w x y z).trace = Fintype.card T * (w:ℂ) := by
  rw [expand,Matrix.trace_sum]
  have ha (t) := leg_unit _ _ (hx t) (hy t)
  have hb (t) := leg_unit _ _ (hy t) (hz t)
  have hc (t) := leg_unit _ _ (hz t) (hx t)
  have hd (t) := proj_trace _ (hx t)
  have he (t) := proj_trace _ (hy t)
  have hf (t) := proj_trace _ (hz t)
  simp [growth,norm_smul,ha,hb,hc,abs_of_nonneg hw,trace_smul,trace_kronecker,hd,he,hf]

theorem slice (u : K → ℂ) :
    block (table w x y z) u =
      ∑ t, ((w * transition u (x t):ℝ):ℂ) • (proj (y t) ⊗ₖ proj (z t)) := by
  rw [expand]
  ext a b
  simp only [block,Matrix.sum_apply,of_apply,Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.ofReal_mul,mul_smul,← sandwich]
  simp only [Matrix.smul_apply,smul_eq_mul,of_apply,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

#print axioms rank
#print axioms size
#print axioms slice
end
end GrowthOrbit
