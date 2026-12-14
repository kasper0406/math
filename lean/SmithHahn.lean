import SmithOverlapSharp
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Data.ZMod.Basic

/-! A concrete valued field for testing the mixed-basis law at a branch. -/
namespace SmithGauge.Hahn
open HahnSeries
open scoped NNReal
noncomputable section

variable {F : Type} [Field F]
local notation "K" => HahnSeries ℝ F

open Classical in
def size (x : K) : ℝ≥0 := if x = 0 then 0 else (Real.exp (-x.order)).toNNReal

theorem size_ne (x : K) (h : x ≠ 0) : (size x : ℝ) = Real.exp (-x.order) := by
  simp only [size,ite_eq_right h,Real.coe_toNNReal _ (Real.exp_pos _).le]

theorem size_mul (x y : K) : size (x*y) = size x * size y := by
  by_cases hx : x = 0
  · simp [hx,size]
  by_cases hy : y = 0
  · simp [hy,size]
  apply NNReal.eq
  rw [NNReal.coe_mul,size_ne _ hx,size_ne _ hy,size_ne _ (mul_ne_zero hx hy),order_mul hx hy,
    neg_add,Real.exp_add]

theorem size_add (x y : K) : size (x+y) ≤ max (size x) (size y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases h : x+y=0
  · simp [h,size]
  have hu := min_order_le_order_add h
  rcases le_total x.order y.order with hh | hh
  · rw [min_eq_left hh] at hu
    apply le_max_of_le_left
    rw [← NNReal.coe_le_coe,size_ne _ h,size_ne _ hx,Real.exp_le_exp]
    exact neg_le_neg hu
  · rw [min_eq_right hh] at hu
    apply le_max_of_le_right
    rw [← NNReal.coe_le_coe,size_ne _ h,size_ne _ hy,Real.exp_le_exp]
    exact neg_le_neg hu

def val (F : Type) [Field F] : Valuation (HahnSeries ℝ F) ℝ≥0 where
  toFun := size
  map_zero' := by simp [size]
  map_one' := by
    apply NNReal.eq
    rw [size_ne _ one_ne_zero,order_one,neg_zero,Real.exp_zero,NNReal.coe_one]
  map_mul' := size_mul
  map_add_le_max' := size_add

theorem length (x : K) (hx : x ≠ 0) : Real.log (val F x) = -x.order := by
  change Real.log (size x) = _
  rw [size_ne _ hx,Real.log_exp]

theorem onto (F : Type) [Field F] :
    Function.Surjective (fun u : (HahnSeries ℝ F)ˣ => Real.log (val F (u : HahnSeries ℝ F))) := by
  intro t
  have hn : single (-t) (1:F) ≠ 0 := single_ne_zero one_ne_zero
  refine ⟨Units.mk0 _ hn,?_⟩
  change Real.log (val F (single (-t) (1:F))) = t
  rw [length _ hn,order_single one_ne_zero,neg_neg]

theorem dense (F : Type) [Field F] : DenseLengths (val F) := (onto F).denseRange

#print axioms dense

end
end SmithGauge.Hahn
