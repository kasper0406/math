import GrowthInternalProfile

/-! A rank estimate for a matrix observed through matching profiles. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α C σ ι ρ H U : Type} [Fintype α] [Fintype C]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype H] [Fintype U]
  {tag : C → α → Finset α}

variable (P : Match tag H U σ ι) (M : Matrix α α ℂ) (μ : ℝ) (hμ : 0 ≤ μ)
  (R : σ → Row ℝ σ)
  (ht : ∀ c h x y, y ∈ tag c x →
    (Fintype.card U : ℝ) * (μ * ‖M x y‖) ≤ R (P.label c h) () (P.first c h x y))

include ht hμ in
omit [Fintype C] [Fintype H] [Fintype ι] [Fintype α] in
private theorem row_lower (c : C) (h : H) (x : α) :
    ((Fintype.card U : ℝ) * μ)^2 * (∑ y ∈ tag c x, ‖M x y‖^2) ≤ ‖R (P.label c h)‖^2 := by
  rw [mul_sum]
  apply le_trans _ (inj_sq _ _ (P.first_inj c h x) (tag c x))
  refine sum_le_sum fun y hy => ?_
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    ((ht c h x y hy).trans (le_abs_self _)) _

include ht hμ in
omit [Fintype C] [Fintype ι] in
private theorem label_lower (c : C) :
    ((Fintype.card H : ℝ)^2 * ((Fintype.card U : ℝ)*μ)^2) * observed M tag c ≤
      (Fintype.card α : ℝ) * (∑ h, ‖R h‖)^2 := by
  classical
  have hs : ∑ h, ‖R (P.label c h)‖ ≤ ∑ h, ‖R h‖ := by
    rw [← sum_image (f := fun h => ‖R h‖) (P.label_inj c).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
  have he (h) : ((Fintype.card U : ℝ)*μ)^2 * observed M tag c ≤
      (Fintype.card α : ℝ) * ‖R (P.label c h)‖^2 := by
    simpa only [observed,← mul_sum,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => row_lower P M μ hμ R ht c h x)
  have ho : 0 ≤ observed M tag c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hw := sum_squared (a := ((Fintype.card U : ℝ)*μ)^2 * observed M tag c)
    (b := Fintype.card α) (by positivity) (by positivity) (fun _ : H => 1)
    (fun h => ‖R (P.label c h)‖) (fun _ => norm_nonneg _) (fun h => by simpa using he h)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hw
  rw [mul_right_comm _ (observed M tag c), mul_comm _ ((Fintype.card H : ℝ)^2)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => norm_nonneg _) hs 2) (by positivity))

include ht hμ in
omit [Fintype ι] in
theorem rank_profile [Nonempty α] (hc : ∀ x y, ∃ c, y ∈ tag c x)
    (L : ℝ) (hl : 0 ≤ L) (m : ℝ) (hm : 0 ≤ m) (hr : M.rank ≤ L)
    (hd : ∀ x, M x x = m) :
    ((Fintype.card H : ℝ)^2 * ((Fintype.card U : ℝ)*μ)^2 * Fintype.card α) * m^2 ≤
      (Fintype.card C : ℝ) * L * (∑ h, ‖R h‖)^2 := by
  classical
  have htr : (Fintype.card α : ℝ) * m ≤ RCLike.re M.trace := by simp [Matrix.trace,hd]
  have he := (GrowthSpreadNext.trace_rank M (by positivity) htr).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  let D := (Fintype.card α : ℝ)
  let A := (Fintype.card H : ℝ)^2 * ((Fintype.card U : ℝ)*μ)^2
  have hs : A * (∑ c, observed M tag c) ≤ Fintype.card C * (D*(∑ h, ‖R h‖)^2) := by
    simpa only [A,D,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using
      sum_le_sum (s := univ) (fun c _ => label_lower P M μ hμ R ht c)
  apply le_of_mul_le_mul_left _ (show 0 < D by unfold D; positivity)
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * (D*m)^2 := by unfold A D; ring
    _ ≤ A * (L * ‖M‖^2) := mul_le_mul_of_nonneg_left he ha
    _ = L * (A * ‖M‖^2) := by ring
    _ ≤ L * (Fintype.card C * (D*(∑ h, ‖R h‖)^2)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (cover_all hc M) ha).trans hs) hl
    _ = _ := by ring

/-- Only the absolute values on tested coordinates need to agree up to
the declared error. No simplicity constraint inside an output row. -/
theorem robust_match [Nonempty α] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (P : Match tag H U σ ι) (hc : ∀ x y, ∃ c, y ∈ tag c x) (L : ℝ) (hl : 0 ≤ L)
    (m : ℝ) (hm : 0 ≤ m) (M : Matrix α α ℂ) (hr : M.rank ≤ L) (hd : ∀ x, M x x = m)
    (v : ρ → AtomMM σ ι I J K) (E : Error σ ι (I × J × K))
    (he : ∀ c h x y, y ∈ tag c x → ∀ u a,
      ‖M x y‖ ≤ ‖cyclic v (P.label c h)
        (P.first c h x y,P.second c h x y u,P.third c h x y u) a‖ +
        ‖E (P.label c h) (P.first c h x y) (P.second c h x y u,P.third c h x y u,a)‖) :
    ((Fintype.card H : ℝ)^2 * ((Fintype.card U : ℝ)*Fintype.card (I × J × K))^2 *
      Fintype.card α) * m^2 ≤ (Fintype.card C : ℝ) * L *
        (growth v + factor U (I × J × K) * ∑ h, ‖E h‖)^2 := by
  have hw := rank_profile P M (Fintype.card (I × J × K)) (by positivity)
    (profile U v E) (fun c h x y hy => profile_bound v E _ _ _ _
      (P.second_inj c h x y) (P.third_inj c h x y) _ (he c h x y hy))
    hc L hl m hm hr hd
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => norm_nonneg _) (profile_cost U v E) 2) (by positivity))

#print axioms robust_match
end
end GrowthInternal
