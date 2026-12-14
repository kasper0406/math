import GrowthChainFixed

/-! Cheap orthogonality constraints inside the prescribed spectral space. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
variable (A B C : τ → Matrix ι ι 𝕜) (P Q : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem cols :
    ‖P * factors A B C‖^2 = ∑ t, g t * ‖applyP P (unitFactor (A t))‖^2 := by
  have he (i : ι × ι) (t : τ) : (P*factors A B C) i t =
      (Real.sqrt (weights A B C t) : 𝕜) * applyP P (unitFactor (A t)) i.1 i.2 := by
    simp only [Matrix.mul_apply,factors,GrowthFrame.X,of_apply,applyP,mul_sum,mul_left_comm]
  rw [GrowthAlignment.rowSquare,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [he,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,Real.sq_sqrt (weights_nonneg _ _ _ _),
    ← mul_sum,Fintype.sum_prod_type,GrowthAlignment.rowSquare]
  rfl

omit [DecidableEq ι] in
theorem compose (X : M) : applyP P (applyP Q X) = applyP (P*Q) X := by
  have he (R : U) (D : M) : GrowthSpreadNext.vec (applyP R D) =
      R * GrowthSpreadNext.vec D := by ext; rfl
  have hh : GrowthSpreadNext.vec (applyP P (applyP Q X)) = GrowthSpreadNext.vec (applyP (P*Q) X) := by
    rw [he,he,he,Matrix.mul_assoc]
  ext i j
  exact congrArg (fun D => D (i,j) ()) hh

omit [DecidableEq ι] in
theorem orth (hp : Proj P) (X Y : M) (hx : applyP P X = 0) :
    (Xᴴ * applyP P Y).trace = 0 := by
  have hh := compression P hp (applyP P Y) X (idem P hp.2 Y)
  rw [hx,Matrix.mul_zero,trace_zero] at hh
  simpa only [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero]
    using congrArg star hh

def dev (X : M) := ‖applyP P (unitFactor X) - applyP Q (unitFactor X)‖

theorem avoid {I : Type} [Fintype I] (D : I → M) {k : ℝ} (hk : 0 ≤ k)
    (hp : Proj P) (hA : GrowthLow.Cap k (P*factors A B C)) :
    ∃ Q : U, Proj Q ∧ P*Q=Q ∧ (∀ i, applyP Q (D i) = 0) ∧
      ∑ t, g t * (dev P Q (A t))^2 ≤ k*Fintype.card I := by
  let F : Matrix (ι × ι) I 𝕜 := Matrix.of fun ij i => D i ij.1 ij.2
  obtain ⟨Q,hq,hi,hqp,hf,ht⟩ := remove P hp.2 F
  have hpq : P*Q=Q := by simpa only [conjTranspose_mul,hp.1,hq] using congrArg conjTranspose hqp
  refine ⟨Q,⟨hq,hi⟩,hpq,?_,?_⟩
  · intro l
    ext i j
    exact congrArg (fun V => V (i,j) l) hf
  have he : Proj (P-Q) := by
    refine ⟨by rw [conjTranspose_sub,hp.1,hq],?_⟩
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,hp.2,hpq,hqp,hi,sub_self,sub_zero]
  have hw := GrowthLow.rightAction hA (P-Q)
  have hv (X : M) : applyP (P-Q) X = applyP P X - applyP Q X := by
    ext i j
    simp only [applyP,of_apply,Matrix.sub_apply,sub_mul,sum_sub_distrib]
  rw [← Matrix.mul_assoc,Matrix.sub_mul,hp.2,hqp,GrowthSpan.projection_norm_sq _ he.1 he.2,
    trace_sub,map_sub,cols] at hw
  simp only [hv] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hk)

#print axioms avoid
end
end GrowthChain
