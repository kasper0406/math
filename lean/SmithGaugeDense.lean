import SmithGaugeNetwork

/-! Rational times suffice for intrinsic local optimality. This covers
divisible value groups even if some positive real radii are missing. -/
namespace SmithGauge
open Finset SmithChart SmithVariation SmithEdge SmithEndpoints
open scoped NNReal
noncomputable section

variable {K V E : Type*} [Field K] (v : Valuation K ℝ≥0)

def DivisibleLengths := ∀ n : ℕ, n ≠ 0 → ∀ u : Kˣ, ∃ d : Kˣ,
  n * Real.log (v (d : K)) = Real.log (v (u : K))

/-- For example the root hypothesis follows from algebraic closure. -/
theorem divisible_of_roots (h : ∀ x : K, ∀ n : ℕ, 0 < n → ∃ z : K, z^n = x) :
    DivisibleLengths v := by
  intro n hn u
  obtain ⟨z,hz⟩ := h (u : K) n (Nat.pos_of_ne_zero hn)
  have he : z ≠ 0 := by
    rintro rfl
    exact u.ne_zero (hz.symm.trans (zero_pow hn))
  refine ⟨Units.mk0 z he,?_⟩
  rw [← hz,map_pow,NNReal.coe_pow,Real.log_pow]
  rfl

theorem rat_time (hv : DivisibleLengths v) {n : ℕ} (a : Fin n → Kˣ) (q : ℚ) :
    ∃ c, Times v a c q := by
  choose d hd using fun i => hv q.den q.den_ne_zero (a i)
  refine ⟨fun i => (d i)^q.num, ?_⟩
  intro i
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  unfold coeff
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, NNReal.coe_zpow, Real.log_zpow,
    ← hd i, Rat.cast_def]
  field_simp

theorem continuous_max {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℝ≥0)
    (c : I → J → ℝ) : Continuous (logMax w c) := by
  let S := (univ : Finset (I × J)).filter (fun x => 0 < w x.1 x.2)
  let f (x : I × J) (t : ℝ) := Real.log (w x.1 x.2) + t * c x.1 x.2
  have he (t : ℝ) : logMax w c t = sSup ((fun x => f x t) '' (S : Set (I × J))) := by
    unfold logMax
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨i,j,h,rfl⟩
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · rintro ⟨⟨i,j⟩,h,rfl⟩
      exact ⟨i,j,(mem_filter.mp h).2,rfl⟩
  rw [funext he]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
    exact continuous_const
  · simp_rw [← Finset.sup'_eq_csSup_image S h]
    exact Continuous.finset_sup'_apply (f := f) h fun _ _ =>
      continuous_const.add (continuous_id.mul continuous_const)

theorem continuous_path {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (a b : Fin n → ℝ) (k : ℕ) : Continuous (path v M a b k) := by
  unfold path
  split
  · exact continuous_const
  · exact continuous_max _ _

theorem continuous_edge {n : ℕ} (hn : 0 < n) (p : ℝ) (M : Matrix (Fin n) (Fin n) K)
    (a b : Fin n → ℝ) : Continuous (edge n p (path v M a b)) := by
  unfold edge inc
  apply Continuous.div_const
  apply Continuous.log
  · exact continuous_finsetSum _ fun i _ =>
      Real.continuous_exp.comp (continuous_const.mul ((continuous_path v M a b (i+1)).sub
        (continuous_path v M a b i)))
  · intro t
    exact (sum_pos (fun _ _ => Real.exp_pos _) (nonempty_range_iff.mpr hn.ne')).ne'

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
  {P : V → Type*} [∀ x, Fintype (P x)] (T : Tables K owner r P) (M : Bonds K r)

omit [Fintype V] in
theorem continuous_star (hn : ∀ e, 0 < r e) (U : Moves v.valuationSubring r)
    (a : Sizes K r) (x : V) : Continuous (starPath v owner r p T M U a x) := by
  unfold starPath localCost site
  refine Continuous.add (Continuous.add (continuous_max _ _) (continuous_finsetSum _ ?_))
    (continuous_finsetSum _ ?_)
  · intro e _
    by_cases h : owner (e,false) = x
    · simp only [h,ite_true]
      exact continuous_edge v (hn e) _ _ _ _
    · simp only [ite_eq_right h]
      exact continuous_const
  · intro e _
    by_cases h : owner (e,true) = x
    · simp only [h,ite_true]
      exact continuous_edge v (hn e) _ _ _ _
    · simp only [ite_eq_right h]
      exact continuous_const

variable (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
include hT hM

omit [Fintype V] in
theorem star_min (hv : DivisibleLengths v) (hn : ∀ e, 0 < r e)
    (hmin : ∀ x G, star v owner r p T M 1 x ≤ star v owner r p T M G x)
    (U : Moves v.valuationSubring r) (a : Sizes K r) (x : V) (t : ℝ) :
    starPath v owner r p T M U a x 0 ≤ starPath v owner r p T M U a x t := by
  rw [star_start v owner r p T M hT hM]
  refine Rat.denseRange_cast.induction_on (p := fun s =>
    star v owner r p T M 1 x ≤ starPath v owner r p T M U a x s) t
    (isClosed_le continuous_const (continuous_star v owner r p T M hn U a x)) ?_
  intro q
  choose c hc using fun h => rat_time v hv (a h) q
  rw [star_time v owner r p T M hT hM U U a c hc x]
  exact hmin x _

/-- At each vertex one may optimize over the original field. Only a
divisible additive group of log lengths is required, not the full real line. -/
theorem divisible_global (hv : DivisibleLengths v) (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hmin : ∀ x G, star v owner r p T M 1 x ≤ star v owner r p T M G x)
    (G : Moves K r) :
    cost v owner r p T M 1 ≤ cost v owner r p T M G := by
  exact chart_global v owner r p T M hT hM hn hp
    (fun U a x t _ => star_min v owner r p T M hT hM hv hn hmin U a x t) G

/-- Characterization for any loop-free fixed network, with arbitrary
invertible competitors and arbitrary nonzero vertex tensors. -/
theorem divisible_iff (hv : DivisibleLengths v) (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) :
    (∀ G, cost v owner r p T M 1 ≤ cost v owner r p T M G) ↔
      (∀ x G, star v owner r p T M 1 x ≤ star v owner r p T M G x) := by
  refine ⟨?_, divisible_global v owner r p T M hT hM hv hn hp⟩
  intro hall x G
  rw [← sub_nonneg, ← mask_diff v owner r p T M hne]
  exact sub_nonneg.mpr (hall _)

#print axioms divisible_of_roots
#print axioms rat_time
#print axioms continuous_star
#print axioms star_min
#print axioms divisible_iff
end
end SmithGauge
