import GrowthRouteMatch

/-! If matching tests see the diagonal as well, there is no restriction
on batch size. -/
namespace GrowthRoute
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α C σ ι ρ H U : Type} [Fintype α] [Fintype C]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype H] [Fintype U]
  {tag : C → α → Finset α}

theorem cover_all (hc : ∀ x y, ∃ c, y ∈ tag c x) (M : Matrix α α ℂ) :
    ‖M‖^2 ≤ ∑ c, observed M tag c := by
  classical
  let e (x y : α) := ‖M x y‖^2
  let obs (x y : α) := ∑ c, if y ∈ tag c x then e x y else 0
  have hs : ∑ x, ∑ y, obs x y = ∑ c, observed M tag c := by
    simp only [obs,observed,e]
    rw [sum_comm (γ := C)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [GrowthAlignment.rowSquare,← hs]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  obtain ⟨c,hc'⟩ := hc x y
  unfold obs
  simpa only [hc', ↓reduceIte,e] using single_le_sum
    (f := fun d => if y ∈ tag d x then e x y else 0)
    (fun _ _ => by split <;> simp [e]) (mem_univ c)

theorem all_match [Nonempty α] (P : Match tag H U σ ι) (hc : ∀ x y, ∃ c, y ∈ tag c x)
    (K : ℝ) (hk : 0 ≤ K) (m : ℝ) (hm : 0 ≤ m) (M : Matrix α α ℂ) (hr : M.rank ≤ K)
    (hd : ∀ x, M x x = m) (v : ρ → Out ℂ σ ι)
    (ht : ∀ c h x y, y ∈ tag c x → ∀ u,
      ‖M x y‖ ≤ ‖entry v (P.label c h) (P.first c h x y,P.second c h x y u,P.third c h x y u)‖) :
    ((Fintype.card H : ℝ)^2 * (Fintype.card U : ℝ)^2 * Fintype.card α) * m^2 ≤
      (Fintype.card C : ℝ) * K * (growth v)^2 := by
  classical
  have htr : (Fintype.card α : ℝ) * m ≤ RCLike.re M.trace := by simp [Matrix.trace,hd]
  have he := (GrowthSpreadNext.trace_rank M (by positivity) htr).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  let D := (Fintype.card α : ℝ)
  let A := (Fintype.card H : ℝ)^2 * (Fintype.card U : ℝ)^2
  have hs : A * (∑ c, observed M tag c) ≤ Fintype.card C * (D*(growth v)^2) := by
    simpa only [A,D,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using
      sum_le_sum (s := univ) (fun c _ => label_match P M v ht c)
  apply le_of_mul_le_mul_left _ (show 0 < D by unfold D; positivity)
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * (D*m)^2 := by unfold A D; ring
    _ ≤ A * (K * ‖M‖^2) := mul_le_mul_of_nonneg_left he ha
    _ = K * (A * ‖M‖^2) := by ring
    _ ≤ K * (Fintype.card C * (D*(growth v)^2)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (cover_all hc M) ha).trans hs) hk
    _ = _ := by ring

end
end GrowthRoute
