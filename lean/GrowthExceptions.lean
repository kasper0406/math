import GrowthEfficient
import GrowthDualTail

/-! A quantitative limit on exceptional labels for a formula that is
near optimal for the joint objective. -/
namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual GrowthSpectral
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

def Short (D : Matrix ι ι 𝕜) (r : ℕ) : Prop :=
  ∃ (u w : Fin r → Matrix Unit ι 𝕜),
    (∀ i j, star (D i j) = ∑ a, u a () i * w a () j) ∧ (∑ a, ‖u a‖*‖w a‖) ≤ r

/-- Cost of replacing an individual term if its first normalized
factor has a decomposition of controlled length and mass. -/
theorem short_weight (h : Efficient b ε A B C) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (r : ℕ) (j : τ) (hs : Short (unitFactor (A j)) r) :
    weights A B C j ≤ 2*((Fintype.card ι : ℝ)*((1+b)*r)+ε) := by
  by_cases hj : A j = 0
  · rw [weights,growth,hj,norm_zero,zero_mul,zero_mul]
    positivity
  obtain ⟨u,w,hu,hw⟩ := hs
  refine (weight_cap A B C h j hj u w hu).trans ?_
  rw [Fintype.card_fin,add_mul (1:ℝ),one_mul]
  gcongr

variable [DecidableEq τ]

theorem filter_energy (s : ℝ) :
    ∑ t, ‖filtered A B C s t ()‖^2 ≤ (Fintype.card τ : ℝ) := by
  have hh := GrowthFrame.proj_contract (small (dictionary A B C) s)
    (low_adj _ _) (low_idem _ _) (response A B C)
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique] at hh
  refine hh.trans ?_
  rw [← show (∑ _ : τ, (1:ℝ)) = Fintype.card τ by simp]
  exact sum_le_sum fun t _ => pow_le_one₀ (norm_nonneg _) (response_le A B C t)

def charge (s m : ℝ) (t : τ) :=
  weights A B C t * max (RCLike.re (filtered A B C s t ()) - m) 0

/-- One-sided weighted charge of an arbitrary exceptional set. Only
the designated labels have to satisfy the short decomposition condition. -/
theorem exceptions (h : Efficient b ε A B C) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (s m : ℝ) (hm : 0 ≤ m) (r : ℕ) (J : Finset τ)
    (hs : ∀ t ∈ J, Short (unitFactor (A t)) r) :
    (∑ t ∈ J, charge A B C s m t)^2 ≤
      (2*((Fintype.card ι : ℝ)*((1+b)*r)+ε))^2 * J.card * Fintype.card τ := by
  let k := 2*((Fintype.card ι : ℝ)*((1+b)*r)+ε)
  let f (t : τ) := ‖filtered A B C s t ()‖
  have hi (t : τ) (ht : t ∈ J) : charge A B C s m t ≤ k*f t := by
    refine mul_le_mul (short_weight A B C h hb he r t (hs t ht)) ?_ (le_max_right _ _)
      (by unfold k; positivity)
    exact max_le ((sub_le_self _ hm).trans (RCLike.re_le_norm _)) (norm_nonneg _)
  have hc : (∑ t ∈ J, charge A B C s m t)^2 ≤ (∑ t ∈ J, k*f t)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun t _ =>
      mul_nonneg (weights_nonneg _ _ _ t) (le_max_right _ _)) (sum_le_sum hi) _
  have hx : (∑ t ∈ J, f t)^2 ≤ J.card * (∑ t ∈ J, f t^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) f
  have hy : ∑ t ∈ J, f t^2 ≤ (Fintype.card τ : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _)).trans
      (filter_energy A B C s)
  rw [← mul_sum,mul_pow] at hc
  refine hc.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hy
    (Nat.cast_nonneg _))) (sq_nonneg _)

/-- It suffices to control the response on the complementary labels.
The exceptional ones may have arbitrarily large individual responses
consistent with the aggregate spectral bound. -/
theorem sparse_penalty (h : Efficient b ε A B C) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (R L : ℝ) (hR : (Fintype.card τ : ℝ) ≤ R) (hr : 0 < R) (hl : 0 < L)
    (hn : 0 < (Fintype.card ι : ℝ))
    (r : ℕ) (J : Finset τ) (hs : ∀ t ∈ J, Short (unitFactor (A t)) r)
    (hc : (2*((Fintype.card ι : ℝ)*((1+b)*r)+ε))^2 * J.card * Fintype.card τ ≤
      ((Fintype.card ι : ℝ)^3/4)^2)
    (hg : ∀ t ∉ J, RCLike.re (filtered A B C (2*R/(Fintype.card ι : ℝ)^3) t ()) ≤ 1/L) :
    (Fintype.card ι : ℝ)^3 * L ≤ 4 * ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  let s := 2*R/(Fintype.card ι : ℝ)^3
  apply penalty_tail A B C h.1 R L hR hr hl hn
  change ∑ t, charge A B C s (1/L) t ≤ _
  rw [← sum_subset (subset_univ J) (fun t _ ht => show charge A B C s (1/L) t = 0 by
    rw [charge,max_eq_right (sub_nonpos.mpr (hg t ht)),mul_zero])]
  exact le_of_sq_le_sq ((exceptions A B C h hb he s (1/L) (by positivity) r J hs).trans hc)
    (by positivity)

end
end GrowthRepair
