import GrowthFilter

/-! Dyadic interpolation with a minimizer, followed by a right derivative at zero. -/
namespace GrowthFilter
open Finset Filter Topology Real
noncomputable section

variable {τ : Type} [Fintype τ]
local notation "F" => τ → ℝ

variable (C : Set (τ → ℝ)) (hm : ∀ x ∈ C, ∀ y ∈ C, mix x y ∈ C)
    (q : τ → ℝ) (hq : q ∈ closure C) (hn : ∀ i, 0 ≤ q i)
    (hb : ∀ x ∈ closure C, ∑ i, q i ≤ ∑ i, x i)

include hm hq hn hb in
theorem slope (x : F) (hx : x ∈ C) (f : F) (hf : ∀ i, 0 < q i → x i ≤ q i * exp (f i)) :
    0 ≤ ∑ i, q i * f i := by
  let r (m : ℕ) := (1/2:ℝ)^m
  have hr (m) : 0 < r m := by unfold r; positivity
  have hs (m : ℕ) : ∃ z ∈ closure C, ∀ i, z i ≤ q i * exp (r (m+1)*f i) := by
    have step (z : F) (hz : z ∈ closure C) (k : ℕ)
        (hw : ∀ i, 0 < q i → z i ≤ q i * exp (r k*f i)) :
        ∃ y ∈ closure C, ∀ i, y i ≤ q i * exp (r (k+1)*f i) := by
      refine ⟨mix q z,closed_mix C hm _ _ hq hz,fun i => ?_⟩
      rcases (hn i).eq_or_lt with he|he
      · simp [mix,← he]
      rw [mix,sqrt_le_iff,mul_pow,← exp_nat_mul,
        show (↑(2:ℕ):ℝ) * (r (k+1)*f i) = r k*f i by unfold r; rw [pow_succ];push_cast;ring]
      exact ⟨by positivity,(mul_le_mul_of_nonneg_left (hw i he) he.le).trans_eq (by ring)⟩
    induction m with
    | zero => exact step x (subset_closure hx) 0 (by simpa [r] using hf)
    | succ m ih =>
      obtain ⟨z,hz,hw⟩ := ih
      exact step z hz (m+1) (fun i _ => hw i)
  let g (t : ℝ) := ∑ i, q i * exp (t*f i)
  have he : HasDerivAt g (∑ i, q i * f i) 0 := by
    unfold g
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (f i)).exp.const_mul (q i))
  have hl : Tendsto (fun m => r (m+1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    · exact Eventually.of_forall fun m => hr (m+1)
  apply ge_of_tendsto' (he.tendsto_slope_zero_right.comp hl)
  intro m
  obtain ⟨z,hz,hw⟩ := hs m
  have hg : g 0 ≤ g (r (m+1)) := by
    simpa [g] using (hb z hz).trans (sum_le_sum (s:=univ) (fun i _ => hw i))
  simp only [Function.comp_apply,zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (hr _).le) (sub_nonneg.mpr hg)

#print axioms slope

end
end GrowthFilter
