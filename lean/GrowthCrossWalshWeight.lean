import GrowthCrossWalshUndo

/-! A diagonal target in the cyclic rearrangement has minimum
Euclidean charge equal to the sum of its absolute values. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι × ι
local notation "T" => J × ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "L" => Matrix (ι × ι × ι) (ι × ι × ι) ℂ

def mags (X : M) := of fun i j => ‖X i j‖

theorem mags_norm (X : M) : ‖mags X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [GrowthAlignment.rowSquare,mags]

theorem diagonal_cost (X Y Z : M) :
    ∑ i : I, ‖term X Y Z i i‖ ≤ growth X Y Z := by
  have h := GrowthCut.tri (mags X) (mags Y) (mags Z)
  rw [mags_norm,mags_norm,mags_norm] at h
  simpa only [mags,of_apply,Matrix.trace,diag_apply,Fintype.sum_prod_type,term_apply,
    norm_mul,growth,RCLike.re_to_real] using h

theorem lower (X Y Z : τ → M) (f : I → ℂ)
    (he : ∑ t, term (X t) (Y t) (Z t) = diagonal f) :
    ∑ i, ‖f i‖ ≤ ∑ t, growth (X t) (Y t) (Z t) := by
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun t _ => diagonal_cost (X t) (Y t) (Z t)))
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have hi := congrArg (fun Q => Q i i) he
  rw [Matrix.sum_apply,Matrix.diagonal_apply_eq] at hi
  rw [← hi]
  exact norm_sum_le _ _

def left (f : I → ℂ) (i : I) := f i • GrowthFilter.unit (i.1,i.2.1)
def mid (i : I) := GrowthFilter.unit (i.2.1,i.2.2)
def right (i : I) := GrowthFilter.unit (i.2.2,i.1)

omit [Fintype ι] in
theorem tile (f : I → ℂ) (i j k : I) :
    term (left f i) (mid i) (right i) j k =
      if i = j then if j = k then f i else 0 else 0 := by
  obtain ⟨a,b,c⟩ := i
  obtain ⟨l,r,s⟩ := j
  obtain ⟨p,q,z⟩ := k
  simp only [term_apply,left,mid,right,GrowthFilter.unit,Matrix.smul_apply,smul_eq_mul,
    of_apply,Prod.mk.injEq]
  split_ifs <;> simp <;> grind

theorem upper (f : I → ℂ) :
    (∑ i, term (left f i) (mid i) (right i)) = diagonal f ∧
    ∑ i, growth (left f i) (mid i) (right i) = ∑ i, ‖f i‖ := by
  constructor
  · ext a b
    simp [Matrix.sum_apply,tile,diagonal_apply]
  simp [growth,left,mid,right,norm_smul,GrowthFilter.unit_norm]

#print axioms diagonal_cost
#print axioms lower
#print axioms upper
end
end GrowthCross.Walsh
