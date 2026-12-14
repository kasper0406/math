import GrowthCrossWalshResidual

/-! Rotating a proposed repair into the sparse coordinates preserves
the Euclidean price of every product. -/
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

variable (D : Matrix ι ι ℂ)

theorem isometry (hD : Frame D) (X : M) : ‖undo D X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hh : (Dᵀ)ᴴ = D := by rw [← hD.real,conjTranspose_conjTranspose]
  have he := square_trace (undo D X)
  rw [undo,conjTranspose_mul,conjTranspose_mul,hh,hD.real,
    Matrix.mul_assoc,← Matrix.mul_assoc D Dᵀ,hD.rows,Matrix.one_mul,
    trace_mul_cycle',← Matrix.mul_assoc D (Dᵀ * X),← Matrix.mul_assoc D Dᵀ,hD.rows,Matrix.one_mul,
    square_trace] at he
  exact RCLike.ofReal_injective he.symm

def turn (X : L) := (Dᵀ ⊗ₖ (Dᵀ ⊗ₖ Dᵀ)) * X * (D ⊗ₖ (D ⊗ₖ D))

theorem turn_inverse (hD : Frame D) (X : L) : turn Dᵀ (turn D X) = X := by
  rw [turn,turn,transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← mul_kronecker_mul,← mul_kronecker_mul,hD.rows,one_kronecker_one,
    one_kronecker_one,Matrix.one_mul,Matrix.mul_assoc,← mul_kronecker_mul,
    ← mul_kronecker_mul,hD.rows,one_kronecker_one,one_kronecker_one,Matrix.mul_one]

omit [DecidableEq ι] in
theorem turn_sum (X Y Z : τ → M) :
    turn D (∑ t, term (X t) (Y t) (Z t)) =
      ∑ t, term (undo D (X t)) (undo D (Y t)) (undo D (Z t)) := by
  simp only [turn,Finset.mul_sum,Finset.sum_mul,term_act,GrowthGauge.right_action,undo]

variable [AddCommGroup ι] (s : J → ι)
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

def gap := (1:L) - ∑ t : T, term (A t) (B t) (C t)

omit [Nonempty J] in
theorem turn_gap (hD : Frame D) (hs : Function.Injective s) :
    turn D (gap D s) = diagonal (residual s) := by
  have h1 : turn D (1:L) = 1 := by
    rw [turn,Matrix.mul_one,← mul_kronecker_mul,← mul_kronecker_mul,columns D hD,
      one_kronecker_one,one_kronecker_one]
  have h2 (X Y : L) : turn D (X-Y) = turn D X - turn D Y := by
    rw [turn,Matrix.mul_sub,Matrix.sub_mul];rfl
  obtain ⟨ha,hb,hc⟩ := undo_all s D hD
  rw [gap,h2,h1,turn_sum]
  simp only [congrFun ha,congrFun hb,congrFun hc]
  exact raw s hs

#print axioms isometry
#print axioms turn_inverse
#print axioms turn_gap
end
end GrowthCross.Walsh
