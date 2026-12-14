import GrowthCrossWalshRepair

/-! Blocking all three physical coordinates simultaneously preserves
the cost inequality across every block, without assuming sparsity. -/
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

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α × β ≃ ι)
local notation "P" => α × α × α
local notation "Q" => β × β × β

def part (X : M) (i j : α) : Matrix β β ℂ :=
  of fun a b => X (e (i,a)) (e (j,b))

def size (X : M) : Matrix α α ℝ := of fun i j => ‖part e X i j‖

theorem size_norm (X : M) : ‖size e X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he (f : ι → ℝ) : ∑ i, f i = ∑ p, f (e p) := (Equiv.sum_comp e f).symm
  rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare]
  conv_rhs =>
    rw [he,Fintype.sum_prod_type]
  simp only [size,of_apply,Real.norm_eq_abs,sq_abs,GrowthAlignment.rowSquare,part]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [he,Fintype.sum_prod_type]

def charge (X Y Z : τ → M) (p : P) :=
  ∑ t, growth (part e (X t) p.1 p.2.1) (part e (Y t) p.2.1 p.2.2)
    (part e (Z t) p.2.2 p.1)

theorem block_price (X Y Z : τ → M) :
    ∑ p, charge e X Y Z p ≤ ∑ t, growth (X t) (Y t) (Z t) := by
  unfold charge
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  have h := GrowthCut.tri (size e (X t)) (size e (Y t)) (size e (Z t))
  rw [size_norm,size_norm,size_norm] at h
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,term_apply,RCLike.re_to_real,
    size,of_apply,mul_assoc] at h
  simp only [growth,mul_assoc,Fintype.sum_prod_type]
  exact h

def merge (p : P) (q : Q) : I := (e (p.1,q.1),e (p.2.1,q.2.1),e (p.2.2,q.2.2))

def trial : (P × Q) ≃ I where
  toFun x := merge e x.1 x.2
  invFun x := (((e.symm x.1).1,(e.symm x.2.1).1,(e.symm x.2.2).1),
    (e.symm x.1).2,(e.symm x.2.1).2,(e.symm x.2.2).2)
  left_inv x := by simp [merge]
  right_inv x := by simp [merge]

variable (X Y Z : τ → Matrix ι ι ℂ) (f : (ι × ι × ι) → ℂ) (he : ∑ t, term (X t) (Y t) (Z t) = diagonal f)

omit [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] in
include he in
theorem block_terms (p : P) :
    ∑ t, term (part e (X t) p.1 p.2.1) (part e (Y t) p.2.1 p.2.2)
      (part e (Z t) p.2.2 p.1) = diagonal (fun q => f (merge e p q)) := by
  ext a b
  have h := congrArg (fun Z => Z (merge e p a) (merge e p b)) he
  simp only [Matrix.sum_apply,diagonal_apply,show merge e p a = merge e p b ↔ a=b by
    change trial e (p,a) = trial e (p,b) ↔ _
    simp] at h
  rw [Matrix.sum_apply,diagonal_apply]
  exact h

#print axioms size_norm
#print axioms block_price
#print axioms block_terms
end
end GrowthCross.Walsh
