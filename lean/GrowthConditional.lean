import GrowthSliceDefs
import GrowthTripleExact

/-! Two families of identities obtained from the coefficient equations.
The one-wire slices keep a full matrix leg. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
variable (A B C : τ → Matrix ι ι ℂ)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def oneX (i : ι) (t : τ) : Matrix (ι × ι) Unit ℂ :=
  of fun u _ => A t i u.1 * C t u.2 i

def oneY (t : τ) : Matrix (ι × ι) Unit ℂ := of fun u _ => B t u.1 u.2

def twoX (u : ι × ι) (t : τ) : Matrix ι Unit ℂ := of fun j _ => A t u.1 j

def twoY (u : ι × ι) (t : τ) : Matrix ι Unit ℂ := of fun j _ => B t j u.2 * C t u.2 u.1

omit [Fintype ι] in
include hid in
theorem one_wire (i : ι) : ∑ t, oneX A C i t * (oneY B t)ᵀ = 1 := by
  ext ⟨j,k⟩ ⟨l,r⟩
  have he := GrowthTriple.coefficient A B C hid ((i,j),(l,r),(k,i))
  simp only [Matrix.sum_apply,Matrix.mul_apply,oneX,oneY,transpose_apply,of_apply,
    Fintype.sum_unique,Matrix.one_apply]
  simp only [GrowthTriple.flat,GrowthTriple.raw,true_and] at he
  refine (sum_congr rfl fun t _ => ?_).trans (he.trans ?_)
  · ring
  simp only [Prod.mk.injEq]
  split_ifs <;> grind

omit [Fintype ι] in
include hid in
theorem two_wires (u : ι × ι) : ∑ t, twoX A u t * (twoY B C u t)ᵀ = 1 := by
  ext j l
  have he := GrowthTriple.coefficient A B C hid ((u.1,j),(l,u.2),(u.2,u.1))
  simp only [Matrix.sum_apply,Matrix.mul_apply,twoX,twoY,transpose_apply,of_apply,
    Fintype.sum_unique,Matrix.one_apply]
  simpa only [GrowthTriple.flat,GrowthTriple.raw,true_and,eq_comm (a:=l) (b:=j)] using he

def leftMass (i : ι) (t : τ) := ∑ j, ‖A t i j‖^2
def rightMass (k : ι) (t : τ) := ∑ j, ‖B t j k‖^2

omit [Fintype τ] in
theorem rows (t : τ) : ∑ i, leftMass A i t = ‖A t‖^2 :=
  (rowSquare _).symm

omit [Fintype τ] in
theorem cols (t : τ) : ∑ k, rightMass B k t = ‖B t‖^2 := by
  rw [rowSquare]
  exact sum_comm

omit [Fintype τ] in
theorem lengths (i : ι) (u : ι × ι) (t : τ) :
    ‖oneX A C i t‖^2 = leftMass A i t * rightMass C i t ∧
    ‖oneY B t‖ = ‖B t‖ ∧
    ‖twoX A u t‖^2 = leftMass A u.1 t ∧
    ‖twoY B C u t‖^2 = rightMass B u.2 t * ‖C t u.2 u.1‖^2 := by
  have hb : ‖oneY B t‖ = ‖B t‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [oneY,rowSquare,Fintype.sum_prod_type,Fintype.sum_unique,of_apply]
  refine ⟨?_,hb,?_,?_⟩ <;>
    simp only [oneX,twoX,twoY,rowSquare,Fintype.sum_prod_type,Fintype.sum_unique,of_apply,
      norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul,leftMass,rightMass]

#print axioms one_wire
#print axioms two_wires
#print axioms lengths
end
end GrowthConditional
