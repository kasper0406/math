import GrowthBasisDualSmall

/-! A union of three threshold sets suffices for the dual test.
A separate estimate allows replacing the retained correlations. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

variable {D E H : τ → Matrix ι ι ℂ} {μ m : ℝ}

theorem light (hD : Frame D μ m) (hE : Frame E μ m) (hH : Frame H μ m)
    (A B C : M) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (u : ℝ) (hu : 0 < u) (hu' : 2*μ ≤ u^2) (hm : 0 ≤ m) :
    ∃ S : Finset τ, (S.card:ℝ)*u^2 ≤ 6 ∧
      ‖(∑ t, ((term (D t) (E t) (H t))ᴴ * term A B C).trace) -
        (∑ t ∈ S, ((term (D t) (E t) (H t))ᴴ * term A B C).trace)‖ ≤
      u + Real.sqrt μ * m := by
  classical
  let X := univ.filter (fun t => u ≤ ‖((D t)ᴴ * A).trace‖)
  let Y := univ.filter (fun t => u ≤ ‖((E t)ᴴ * B).trace‖)
  let Z := univ.filter (fun t => u ≤ ‖((H t)ᴴ * C).trace‖)
  let S := X ∪ Y ∪ Z
  refine ⟨S,?_,?_⟩
  · have hs : (S.card : ℝ) ≤ X.card + (Y.card : ℝ) + Z.card := by
      exact_mod_cast (card_union_le (X ∪ Y) Z).trans (Nat.add_le_add_right (card_union_le X Y) _)
    have h1 : (X.card:ℝ)*u^2 ≤ 2 := size hD A ha u hu hu'
    have h2 : (Y.card:ℝ)*u^2 ≤ 2 := size hE B hb u hu hu'
    have h3 : (Z.card:ℝ)*u^2 ≤ 2 := size hH C hc u hu hu'
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hs (sq_nonneg u)]
  rw [← sum_add_sum_compl S,add_sub_cancel_left]
  refine small_sum hD hE hH A B C ha hb hc u hu hm Sᶜ ?_ ?_ ?_
  · intro t ht
    exact le_of_not_ge (fun hh => mem_compl.mp ht (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ t,hh⟩))))))
  · intro t ht
    exact le_of_not_ge (fun hh => mem_compl.mp ht (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ t,hh⟩))))))
  intro t ht
  exact le_of_not_ge (fun hh => mem_compl.mp ht
    (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ t,hh⟩))))

omit [Fintype τ] in
theorem perturb (S : Finset τ) {x y z a b c : τ → ℂ} {e : ℝ}
    (_hx : ∀ t, ‖x t‖ ≤ 1) (hy : ∀ t, ‖y t‖ ≤ 1) (hz : ∀ t, ‖z t‖ ≤ 1)
    (ha : ∀ t, ‖a t‖ ≤ 1) (hb : ∀ t, ‖b t‖ ≤ 1) (_hc : ∀ t, ‖c t‖ ≤ 1)
    (hxa : ∀ t, ‖x t - a t‖ ≤ e) (hyb : ∀ t, ‖y t - b t‖ ≤ e)
    (hzc : ∀ t, ‖z t - c t‖ ≤ e) :
    ‖(∑ t ∈ S, x t * (y t * z t)) - (∑ t ∈ S, a t * (b t * c t))‖ ≤ 3*(S.card:ℝ)*e := by
  have hp (w r s : ℂ) (hw : ‖w‖ ≤ e) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
      ‖w * r * s‖ ≤ e := by
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hs).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hr).trans hw)
  have he (t : τ) : ‖x t * (y t * z t) - a t * (b t * c t)‖ ≤ 3*e := by
    rw [show x t * (y t * z t) - a t * (b t * c t) =
      (x t - a t) * y t * z t + (y t - b t) * a t * z t + (z t - c t) * a t * b t by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have h1 := hp _ _ _ (hxa t) (hy t) (hz t)
    have h2 := hp _ _ _ (hyb t) (ha t) (hz t)
    have h3 := hp _ _ _ (hzc t) (ha t) (hb t)
    linarith only [h1,h2,h3]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => he t).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

#print axioms light
#print axioms perturb
end
end GrowthBasis.Dual
