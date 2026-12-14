import GrowthRouteDirect

/-! Amplifying a rank test by disjoint second and third coordinates. -/
namespace GrowthRoute
open Matrix Finset GrowthShared GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α C σ ι ρ H U : Type} [Fintype α] [Fintype C]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype H] [Fintype U]
  {tag : C → α → Finset α}

structure Match (tag : C → α → Finset α) (H U σ ι : Type) where
  label : C → H → σ
  first : C → H → α → α → σ
  second : C → H → α → α → U → ι
  third : C → H → α → α → U → ι
  label_inj : ∀ c, Function.Injective (label c)
  first_inj : ∀ c h x, Function.Injective (first c h x)
  second_inj : ∀ c h x y, Function.Injective (second c h x y)
  third_inj : ∀ c h x y, Function.Injective (third c h x y)


omit [Fintype U] in
private theorem inj_sq {𝕜 : Type} [RCLike 𝕜] (v : Row 𝕜 ι) (j : U → ι)
    (hj : Function.Injective j) (S : Finset U) :
    (∑ u ∈ S, ‖v () (j u)‖^2) ≤ ‖v‖^2 := by
  classical
  rw [GrowthAlignment.rowSquare,Fintype.sum_unique,← sum_image (f := fun a => ‖v () a‖^2) hj.injOn]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem matching (y z : Row ℂ ι) (j k : U → ι)
    (hj : Function.Injective j) (hk : Function.Injective k) :
    (∑ u, ‖y () (j u)‖ * ‖z () (k u)‖) ≤ ‖y‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (sum_mul_sq_le_sq_mul_sq univ (fun u => ‖y () (j u)‖) (fun u => ‖z () (k u)‖)).trans
  exact mul_le_mul (inj_sq y j hj _) (inj_sq z k hk _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private def profile (h : σ) (v : Out ℂ σ ι) : Row ℝ σ :=
  Matrix.of fun _ i => ‖v.x () i‖ * (‖retain h v.y‖ * ‖retain h v.z‖)

private theorem norm_profile (h : σ) (v : Out ℂ σ ι) :
    ‖profile h v‖ = mass (part h v) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold mass; positivity)).mp
  simp only [profile,part,mass,mul_pow, GrowthAlignment.rowSquare,Fintype.sum_unique,
    Matrix.of_apply,Real.norm_eq_abs,sq_abs,← sum_mul]

omit [Fintype σ] in
private theorem entry_sum (v : ρ → Out ℂ σ ι) (h i : σ) (j k : U → ι)
    (hj : Function.Injective j) (hk : Function.Injective k) :
    (∑ u, ‖entry v h (i,j u,k u)‖) ≤ ‖(∑ t, profile h (v t)) () i‖ := by
  rw [Matrix.sum_apply,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  calc
    _ ≤ ∑ u, ∑ t, ‖(v t).x () i‖ *
        (‖retain h (v t).y () (j u)‖ * ‖retain h (v t).z () (k u)‖) := by
      refine sum_le_sum fun u _ => ?_
      simpa only [entry,value_apply,retain,Matrix.of_apply,norm_mul] using
        norm_sum_le univ (fun t => (v t).x () i *
          ((v t).y () (h,j u) * (v t).z () (h,k u)))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (matching _ _ j k hj hk) (norm_nonneg _)

variable (P : Match tag H U σ ι) (M : Matrix α α ℂ) (v : ρ → Out ℂ σ ι)
  (ht : ∀ c h x y, y ∈ tag c x → ∀ u,
    ‖M x y‖ ≤ ‖entry v (P.label c h) (P.first c h x y,P.second c h x y u,P.third c h x y u)‖)

include ht in
omit [Fintype C] [Fintype H] [Fintype α] in
private theorem row_match (c : C) (h : H) (x : α) :
    (Fintype.card U : ℝ)^2 * (∑ y ∈ tag c x, ‖M x y‖^2) ≤
      (∑ t, mass (part (P.label c h) (v t)))^2 := by
  let R := ∑ t, profile (P.label c h) (v t)
  have he (y) (hy : y ∈ tag c x) : (Fintype.card U : ℝ) * ‖M x y‖ ≤ ‖R () (P.first c h x y)‖ := by
    have hh := (sum_le_sum (s := univ) (fun u _ => ht c h x y hy u)).trans
      (entry_sum v (P.label c h) (P.first c h x y) _ _ (P.second_inj c h x y) (P.third_inj c h x y))
    simpa [R] using hh
  rw [mul_sum]
  have hr : ‖R‖ ≤ ∑ t, mass (part (P.label c h) (v t)) := by
    simpa only [R,norm_profile] using norm_sum_le univ (fun t => profile (P.label c h) (v t))
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hr 2)
  apply le_trans _ (inj_sq R _ (P.first_inj c h x) (tag c x))
  refine sum_le_sum fun y hy => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (he y hy) _


include ht in
omit [Fintype C] in
theorem label_match (c : C) :
    ((Fintype.card H : ℝ)^2 * (Fintype.card U : ℝ)^2) * observed M tag c ≤
      (Fintype.card α : ℝ) * (growth v)^2 := by
  classical
  let m := fun a => ∑ t, mass (part a (v t))
  have hm (a) : 0 ≤ m a := sum_nonneg fun _ _ => by unfold mass; positivity
  have hs : ∑ h, m (P.label c h) ≤ growth v := by
    rw [← sum_image (f := m) (P.label_inj c).injOn]
    refine (sum_le_univ_sum_of_nonneg hm).trans ?_
    unfold m
    rw [sum_comm]
    exact sum_le_sum fun t _ => sum_part (v t)
  have he (h) : (Fintype.card U : ℝ)^2 * observed M tag c ≤
      (Fintype.card α : ℝ) * (m (P.label c h))^2 := by
    simpa only [observed,← mul_sum,sum_const,card_univ,nsmul_eq_mul,m] using
      sum_le_sum (s := univ) (fun x _ => row_match P M v ht c h x)
  have ho : 0 ≤ observed M tag c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hw := sum_squared (a := (Fintype.card U : ℝ)^2 * observed M tag c)
    (b := Fintype.card α) (by positivity) (by positivity) (fun _ : H => 1)
    (fun h => m (P.label c h)) (fun _ => hm _) (fun h => by simpa using he h)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hw
  rw [mul_right_comm _ (observed M tag c), mul_comm _ ((Fintype.card H : ℝ)^2)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => hm _) hs 2) (by positivity))

private theorem combine_match (A D Q K b m S G : ℝ)
    (ha : 0 ≤ A) (hd : 0 < D) (hk : 0 ≤ K) (hk' : 2*K ≤ D)
    (he : (D*b)^2 ≤ K*m) (hc : m ≤ D*b^2 + S)
    (ht : A*S ≤ Q*(D*G^2)) : A*D*b^2 ≤ 2*Q*K*G^2 := by
  apply le_of_mul_le_mul_left _ hd
  have h1 := mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hc hk)) (show 0 ≤ 2*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hk' (show 0 ≤ A*D*b^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*K by positivity)
  linarith only [h1,h2,h3]

/-- At fixed first coordinate, injective pairings of second and third
coordinates yield a full linear gain in the size of the matching. -/
theorem rank_match [Nonempty α] (P : Match tag H U σ ι) (hc : Directed tag)
    (K : ℝ) (hk : 0 ≤ K) (hk' : 2*K ≤ Fintype.card α)
    (m : ℝ) (hm : 0 ≤ m) (M : Matrix α α ℂ) (hr : M.rank ≤ K)
    (hd : ∀ x, M x x = m) (v : ρ → Out ℂ σ ι)
    (ht : ∀ c h x y, y ∈ tag c x → ∀ u,
      ‖M x y‖ ≤ ‖entry v (P.label c h) (P.first c h x y,P.second c h x y u,P.third c h x y u)‖) :
    ((Fintype.card H : ℝ)^2 * (Fintype.card U : ℝ)^2 * Fintype.card α) * m^2 ≤
      2 * (Fintype.card C : ℝ) * K * (growth v)^2 := by
  classical
  have htr : (Fintype.card α : ℝ) * m ≤ RCLike.re M.trace := by
    simp [Matrix.trace,hd]
  have he := (GrowthSpreadNext.trace_rank M (by positivity) htr).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  refine combine_match _ _ _ _ _ _ _ _ (by positivity) (by positivity) hk hk' he
    (directed_cover hc M m hd) ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] using
    sum_le_sum (s := univ) (fun c _ => label_match P M v ht c)

#print axioms rank_match
end
end GrowthRoute
