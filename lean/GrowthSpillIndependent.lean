import GrowthSpillDelete

/-! A common independent family of labels with many large singular values. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTurn

theorem delete_gap {x m e j : ℝ} (hx : 0 < x) (hm : x^2 ≤ m)
    (hu : 4*m ≤ x^3) (hj : 8*j ≤ x^2) (he : 0 ≤ e)
    (h : ∀ k : ℝ, 0 < k → x^3 ≤ e + 2*x*(e/k)+2*x*j+(1+k)*m) :
    x^5 ≤ 36*m*e := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  let k := x^3/(4*m)
  have hk : 0 < k := by unfold k; positivity
  have hh : k*(4*m) = x^3 := div_mul_cancel₀ _ (by positivity)
  have h₁ : x^3 ≤ 4*(e + 2*x*(e/k)) := by
    linarith only [h k hk,hh,hu,mul_le_mul_of_nonneg_left hj hx.le]
  have h₂ : x^2*(2*x*(e/k)) = 8*e*m := by unfold k; field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),h₂,
    mul_le_mul_of_nonneg_right hm he]

def large (C : M) (δ : ℝ) : Finset ι := univ.filter (fun i => δ < sigma C i)

local notation "R" => (Fintype.card τ:ℝ)

theorem independent (A B C : τ → M)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (u j : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : n^2 ≤ R*u) (hu : 4*(R*u) ≤ n^3) (hj : 8*(j:ℝ) ≤ n^2)
    (hg : 36*(R*u)*(price A B C * δ) < n^5) :
    ∃ J : Finset τ, J.card = j ∧ (∀ t ∈ J, u < (large (C t) δ).card) ∧
      LinearIndependent 𝕜 (fun t:J => unitFactor (A t.val)) ∧
      LinearIndependent 𝕜 (fun t:J => unitFactor (B t.val)) := by
  classical
  let F := fun t => unitFactor (A t)
  let G := fun t => unitFactor (B t)
  let g := fun t => growth (A t) (B t) (C t)
  let S := fun t => (g t : 𝕜) • unitFactor (C t)
  let T := fun t => (g t : 𝕜) • tail (C t) (large (C t) δ)
  have h : ∑ t, term (F t) (G t) (S t) = 1 := by
    simp only [F,G,S,g,restore_term,hid]
  have he (t) : Small (g t*δ) (S t-T t) := by
    unfold S T
    rw [← smul_sub]
    apply scale_small
    apply cutoff
    intro i hi
    exact le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)
  apply choose_independent F G (fun t => u < (large (C t) δ).card) j
  intro J hJ
  by_contra! hbad
  have hm' (t) (ht : u < (T t).rank) :
      F t ∈ Submodule.span 𝕜 (F '' (J:Set τ)) ∨ G t ∈ Submodule.span 𝕜 (G '' (J:Set τ)) := by
    apply or_iff_not_imp_left.mpr
    exact hbad t (ht.trans_le ((rank_scale _ _).trans (head_rank _ _)))
  apply hg.not_ge
  refine delete_gap hn hm hu (j := J.card) ?_ (by unfold price; positivity) ?_
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ.le) (by norm_num : (0:ℝ) ≤ 8)).trans hj
  intro k hk
  have hv := deleted F G S h T (fun t => g t*δ) (fun t => by unfold g growth; positivity)
    he J u hm' (fun t => unit_le _) (fun t => unit_le _) hk
  rw [← Finset.sum_mul] at hv
  exact hv

#print axioms independent

omit [Fintype τ] in
theorem independent_raw (F : τ → M)
    (h : LinearIndependent 𝕜 (fun t => unitFactor (F t))) : LinearIndependent 𝕜 F := by
  have hn (t) : (‖F t‖:𝕜) ≠ 0 := by
    intro ht
    apply h.ne_zero t
    simp [unitFactor,ht]
  have hi := h.units_smul (fun t => Units.mk0 _ (hn t))
  have hs : (fun t => (Units.mk0 _ (hn t)) • unitFactor (F t)) = F := by
    funext t
    change (‖F t‖:𝕜) • unitFactor (F t) = F t
    rw [unitFactor,smul_smul,mul_inv_cancel₀ (hn t),one_smul]
  exact hs ▸ hi

theorem independent_outputs (A B O : τ → M)
    (h : GrowthAlgorithm.Computes A B O)
    (u j : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : n^2 ≤ R*u) (hu : 4*(R*u) ≤ n^3) (hj : 8*(j:ℝ) ≤ n^2)
    (hg : 36*(R*u)*(price A B O * δ) < n^5) :
    ∃ J : Finset τ, J.card = j ∧ (∀ t ∈ J, u < (large (O t)ᵀ δ).card) ∧
      LinearIndependent 𝕜 (fun t:J => A t.val) ∧
      LinearIndependent 𝕜 (fun t:J => B t.val) := by
  have he : price A B (fun t => (O t)ᵀ) = price A B O := by
    simp only [price,frobenius_norm_transpose]
  obtain ⟨J,hJ,hσ,hA,hB⟩ := independent A B _ (GrowthAlgorithm.coefficients A B O h)
    u j δ hn hd hm hu hj (by rw [he]; exact hg)
  exact ⟨J,hJ,hσ,independent_raw _ hA,independent_raw _ hB⟩

#print axioms independent_outputs

end
end GrowthSpill
