import GrowthJointFejer

/-! A triangular-kernel estimate for arbitrary nonnegative real labels
on three factors. -/
namespace GrowthJoint.Fejer
open Finset
open scoped ComplexConjugate
noncomputable section

open Filter Topology

theorem ratio (d a : ℕ) {x : ℝ} (hx : 0 < x) :
    max (d / x - a / x) 0 = ((d-a : ℕ) : ℝ) / x := by
  rw [← sub_div]
  rcases le_total a d with h | h
  · rw [Nat.cast_sub h,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hx.le
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) hx.le

variable {I : Type*} [Fintype I]

theorem real_bound (f : I → ℂ) (a b c : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    {d G : ℝ} (hd : 0 ≤ d)
    (h : ∀ (k : ℝ → ℕ) (z : ℂ), ‖z‖=1 →
      ‖∑ i, f i * z^(k (a i)+k (b i)+k (c i))‖ ≤ G) :
    ‖∑ i, f i * (max (d - (a i + b i + c i)) 0 : ℝ)‖ ≤ d*G := by
  let k := fun (x t : ℝ) => ⌊t*x⌋₊
  let w := fun x i => k x (a i)+k x (b i)+k x (c i)
  let r := fun x i => max ((k x d : ℝ)/x - (w x i : ℝ)/x) 0
  have hw (i) : Tendsto (fun x => (w x i : ℝ)/x) atTop (𝓝 (a i + b i + c i)) := by
    simpa only [w,k,Nat.cast_add,add_div] using
      ((tendsto_nat_floor_mul_div_atTop (ha i)).add
        (tendsto_nat_floor_mul_div_atTop (hb i))).add (tendsto_nat_floor_mul_div_atTop (hc i))
  have hr (i) : Tendsto (fun x => r x i) atTop (𝓝 (max (d - (a i + b i + c i)) 0)) :=
    ((tendsto_nat_floor_mul_div_atTop hd).sub (hw i)).max tendsto_const_nhds
  have hl := tendsto_finsetSum univ (fun i _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hr i)).const_mul (f i))
  refine le_of_tendsto_of_tendsto hl.norm
    ((tendsto_nat_floor_mul_div_atTop hd).mul_const G) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change ‖∑ i, f i * (r x i : ℂ)‖ ≤ (k x d:ℝ)/x * G
  have he (i) : f i * (r x i : ℂ) = f i * ((k x d - w x i : ℕ) : ℂ) / x := by
    unfold r
    rw [ratio _ _ hx,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_assoc]
  simp_rw [he]
  rw [← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (bound f (w x) (k x d) (h (k x))) hx.le

#print axioms real_bound
end
end GrowthJoint.Fejer
