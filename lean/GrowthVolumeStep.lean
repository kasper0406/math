import GrowthVolume

/-! Adding one coefficient multiplies squared volume by its squared distance
to the span of the other coefficients. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

theorem extend (F : τ → M) (f : J → τ) (h : 0 < sqvol F f) (t : τ) :
    sqvol F (Sum.elim (fun _ : Unit => t) f) =
    sqvol F f * ‖applyP (away F f) (F t)‖^2 := by
  let X := cols F f
  let y := GrowthSpreadNext.vec (F t)
  let G := Xᴴ * X
  let P := away F f
  have hp : Proj P := (clean F f h).1
  let _ : Invertible G := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h))
  let Z := cols F (Sum.elim (fun _ : Unit => t) f)
  have he : Zᴴ * Z = fromBlocks (yᴴ*y) (yᴴ*X) (Xᴴ*y) G := by
    ext (a|a) (b|b) <;> rfl
  have hm : yᴴ * y - yᴴ * X * G⁻¹ * (Xᴴ * y) = (P*y)ᴴ * (P*y) := by
    rw [conjTranspose_mul,hp.1,Matrix.mul_assoc yᴴ P,← Matrix.mul_assoc P,hp.2]
    change _ = yᴴ * ((1-X*G⁻¹*Xᴴ)*y)
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc]
  have hu : ((P*y)ᴴ * (P*y)).trace = ((‖applyP P (F t)‖^2:ℝ):𝕜) := by
    have hh : P*y = GrowthSpreadNext.vec (applyP P (F t)) := by ext; rfl
    rw [trace_mul_comm,rect_trace,hh,vec_norm]
  have hv : ((P*y)ᴴ * (P*y)).det = ((P*y)ᴴ * (P*y)).trace := by
    rw [det_unique,Matrix.trace,Fintype.sum_unique,diag_apply]
  change ‖(Zᴴ*Z).det‖ = ‖G.det‖ * ‖applyP P (F t)‖^2
  rw [he,det_fromBlocks₂₂,invOf_eq_nonsing_inv,hm,hv,hu,norm_mul,RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _)]

variable {k : ℕ}

def pivot (i : Fin (k+1)) : Unit ⊕ Fin k ≃ Fin (k+1) :=
  ((Equiv.sumComm Unit (Fin k)).trans (Equiv.optionEquivSumPUnit (Fin k)).symm).trans
    (finSuccEquiv' i).symm

theorem pivot_left (i : Fin (k+1)) (u : Unit) : pivot i (Sum.inl u) = i :=
  finSuccEquiv'_symm_none i

theorem pivot_right (i : Fin (k+1)) (j : Fin k) : pivot i (Sum.inr j) = i.succAbove j :=
  finSuccEquiv'_symm_some i j

theorem drop (F : τ → M) (f : Fin (k+1) → τ) (i : Fin (k+1))
    (h : 0 < sqvol F (f ∘ i.succAbove)) :
    sqvol F f = sqvol F (f ∘ i.succAbove) *
      ‖applyP (away F (f ∘ i.succAbove)) (F (f i))‖^2 := by
  have hf : f ∘ pivot i = Sum.elim (fun _ : Unit => f i) (f ∘ i.succAbove) := by
    funext x
    cases x <;> simp [pivot_left,pivot_right]
  rw [← sqvol_equiv F f (pivot i),hf,extend F _ h]

#print axioms drop

end
end GrowthVolume
