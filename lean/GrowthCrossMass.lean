import GrowthCrossHarmonic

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

variable [DecidableEq τ]

/-- Only the off-diagonal row energy of the chosen high centers matters. -/
theorem subset_matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d L : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 < c) (hL : 0 ≤ L)
    (hd : 1+3*u*k ≤ d) (hg : (∑ t, g t) ≤ k*(n^2/8)) (S : Finset τ) (m : ℕ) :
    let P := low A B C k
    let Q := low B C A k
    let R := low C A B k
    (∀ t ∈ S, d+c*g t < value A B C P Q R t ∧ row A B C P Q t ≤ L) →
    2*(m:ℝ)*k*(8*d^2+2*k*L) < (c*(d-1-3*u*k))^2*(∑ t ∈ S, g t) →
      Pairs (strong A B C P Q R c d u) m := by
  intro P Q R ht hm
  have hd₀ := (show 0 < 1+3*u*k by positivity).trans_le hd
  have hv : S ⊆ univ.filter (fun t => d+c*g t < value A B C P Q R t) :=
    fun t h => mem_filter.mpr ⟨mem_univ t,(ht t h).1⟩
  have hw : (∑ t ∈ S, g t) / (8*d^2 + 2*k*L) ≤ harmonic A B C P Q R k c d := by
    rw [sum_div]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv ?_)
    · refine sum_le_sum fun t h => ?_
      have hr := row_nn A B C P Q t
      exact div_le_div_of_nonneg_left (by unfold growth; positivity) (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht t h).2 (by positivity)))
    intro t _ _
    have hr := row_nn A B C P Q t
    unfold growth
    positivity
  apply harmonic_matching A B C hid hk hu hc hd hg m
  rw [← lt_div_iff₀ (by positivity : 0 < 8*d^2+2*k*L), mul_div_assoc] at hm
  exact hm.trans_le (mul_le_mul_of_nonneg_left hw (sq_nonneg _))

/-- The matching uses all three unchanged spectral cutoffs. The subset
only certifies the mass of high centers with bounded two-leg crowding. -/
theorem subset_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G L : ℝ} (hG : 0 < G) (hg : (∑ t, g t) ≤ G) (hr : 0 < r)
    (hs : 32*r ≤ n^3) (hL : 0 ≤ L) (S : Finset τ) (m : ℕ) :
    let k := 8*G/n^2
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*k)
    let P := low A B C k
    let Q := low B C A k
    let R := low C A B k
    (∀ t ∈ S, d+c*g t < value A B C P Q R t ∧ row A B C P Q t ≤ L) →
    524288*m*G^3*(n^8+512*G*r^2*L) < n^16*(∑ t ∈ S, g t) →
      Pairs (strong A B C P Q R c d u) m := by
  intro k c d u P Q R ht hm
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 2 ≤ d := by
    unfold d
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith only [hd]) (by positivity)
  have he : 3*u*k = (d-1)/2 := by unfold u; field_simp; ring
  have hg' : (∑ t, g t) ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  refine subset_matching A B C hid hk hu hc hL (by linarith only [hd,he]) hg' S m ht ?_
  have h₄ : 2*(m:ℝ)*k*(8*d^2+2*k*L) <
      (c*(d/4))^2*(∑ t ∈ S, g t) := by
    unfold k c d
    field_simp
    linarith only [hm]
  have h₅ : d/4 ≤ d-1-3*u*k := by linarith only [hd,he]
  have hd₀ : 0 ≤ d/4 := by linarith only [hd]
  exact h₄.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₅ hc.le) 2)
    (sum_nonneg fun _ _ => by unfold growth; positivity))

#print axioms subset_budget
end
end GrowthCross
