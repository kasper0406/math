import GrowthFoldExponent
import GrowthFront
import GrowthTurnSpectral

/-! A one-wire flattening in which the first two coefficient spaces
act on opposite sides. The third matrix may be arbitrary. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def col (A : M) : Matrix ((ι × ι) × ι) ι 𝕜 :=
  of fun x k => if x.2 = k then A x.1.1 x.1.2 else 0

def row (B : M) : Matrix ι ((ι × ι) × ι) 𝕜 :=
  of fun l y => if y.1.1 = l then B y.1.2 y.2 else 0

def piece (A B C : M) := col A * C * row B

theorem entry (A B C : M) (i j k l p q : ι) :
    piece A B C ((i,j),k) ((l,p),q) = A i j * (B p q * C k l) := by
  simp [piece,col,row,Matrix.mul_apply,ite_mul,mul_ite]
  ring

theorem trace_piece (A B C : M) : (piece A B C).trace = (A * (B*C)).trace := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,entry,Matrix.mul_apply,Finset.mul_sum]

def liftL (P : U) : W := P ⊗ₖ (1 : M)
def liftR (Q : U) : W := of fun x y =>
  if x.1.1 = y.1.1 then Q (y.1.2,y.2) (x.1.2,x.2) else 0

theorem action (P Q : U) (A B C : M) :
    liftL P * piece A B C * liftR Q = piece (applyP P A) (applyP Q B) C := by
  have ha : liftL P * col A = col (applyP P A) := by
    ext ⟨⟨i,j⟩,k⟩ l : 1
    simp [liftL,col,applyP,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
      Matrix.one_apply,ite_mul,mul_ite]
  have hb : row B * liftR Q = row (applyP Q B) := by
    ext l ⟨⟨i,j⟩,k⟩ : 1
    simp [liftR,row,applyP,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
    split_ifs <;> simp_all [mul_comm]
  rw [piece,← Matrix.mul_assoc,← Matrix.mul_assoc,ha,Matrix.mul_assoc _ (row B),hb,piece]

def ProjW (P : W) := Pᴴ=P ∧ P*P=P

theorem projL (P : U) (hp : Proj P) : ProjW (liftL P) := by
  refine ⟨?_,?_⟩
  · rw [liftL,conjTranspose_kronecker,hp.1,conjTranspose_one]
  · rw [liftL,← mul_kronecker_mul,hp.2,Matrix.one_mul]

theorem projR (Q : U) (hq : Proj Q) : ProjW (liftR Q) := by
  constructor
  · ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,p⟩,q⟩ : 1
    have hu := congrArg (fun D => D (p,q) (j,k)) hq.1
    simp only [conjTranspose_apply] at hu
    by_cases h : i=l
    · simp [liftR,h,hu]
    · simp [liftR,h,Ne.symm h]
  · ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,p⟩,q⟩ : 1
    have hu := congrArg (fun D => D (p,q) (j,k)) hq.2
    simp only [Matrix.mul_apply,Fintype.sum_prod_type] at hu
    simp [liftR,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
    split_ifs <;> simp_all [mul_comm]

#print axioms action
#print axioms projR

end
end GrowthSpill
