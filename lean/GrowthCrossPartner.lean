import GrowthCrossWitness
/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R
theorem witness (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (X Y Z D E : M) (hx : applyP P X = X) (hy : applyP Q Y = Y)
    (hz : applyP R Z = Z) (hd : applyP R D = D) (he : applyP R E = E)
    (hx' : ‖X‖ ≤ 1) (hy' : ‖Y‖ ≤ 1) (hz' : ‖Z‖ ≤ 1) (hd' : ‖D‖ ≤ 1) (he' : ‖E‖ ≤ 1)
    (t : τ) (ht : 1+9*u*k < hit X Y D (A t) (B t) (C t)) :
    ∃ s ≠ t, response A B C X Y D u s + response A B C X Y Z u s +
      response A B C X Y E u s < -hit X Y D (A s) (B s) (C s) := by
  let f s := hit X Y D (A s) (B s) (C s)
  let w s := response A B C X Y D u s + response A B C X Y Z u s + response A B C X Y E u s
  have hw (s) : 0 ≤ w s := add_nonneg
    (add_nonneg (response_nn _ _ _ _ _ _ hu s) (response_nn _ _ _ _ _ _ hu s))
    (response_nn _ _ _ _ _ _ hu s)
  have hs : ∑ s, f s ≤ 1 := by
    unfold f hit
    rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,← conjTranspose_sum,col_trace A B C hid]
    refine (GrowthCut.tri _ _ _).trans ?_
    calc
      _ ≤ 1 * 1 * (1:ℝ) := by gcongr
      _ = 1 := by norm_num
  have hh : ∑ s, w s ≤ 9*u*k := by
    unfold w
    rw [sum_add_distrib,sum_add_distrib]
    linarith only [response_le A B C P Q R hu hA hB hC X Y Z hx hy hz hx' hy' hz',
      response_le A B C P Q R hu hA hB hC X Y D hx hy hd hx' hy' hd',
      response_le A B C P Q R hu hA hB hC X Y E hx hy he hx' hy' he']
  by_contra! h
  have hp (s) : 0 ≤ f s + w s := by
    by_cases hst : s=t
    · subst s
      exact add_nonneg ((show 0 ≤ 1+9*u*k by positivity).trans ht.le) (hw _)
    exact neg_le_iff_add_nonneg'.mp (h s hst)
  have hl := (le_add_of_nonneg_right (a:=f t) (hw t)).trans
    (single_le_sum (f:=fun s => f s + w s) (fun s _ => hp s) (mem_univ t))
  rw [sum_add_distrib] at hl
  exact ht.not_ge (hl.trans (add_le_add hs hh))

#print axioms witness
end
end GrowthCross
