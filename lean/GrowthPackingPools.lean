import GrowthPackingSparse

/-! Any collection of small groups with weights summing to one on
the exterior nodes pays a common lower bound. Groups may overlap. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

variable {G : Type*} [Fintype G]

def Groups (w d h : ℕ) (u : G → ℕ → 𝕜) : Prop :=
  h ≤ w ∧ (∀ k ∈ nodes w d, ∑ g, u g k = 1) ∧
  ∀ g, ∃ H ⊆ rest w d, H.card ≤ h ∧ ∀ j ∈ rest w d, j ∉ H → u g j = 0

theorem pooled {u : G → ℕ → 𝕜} (hu : Groups w d h u) :
    (2:ℝ)^d - 1 ≤ (d:ℝ) * (((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 * ∑ g, paid w d (u g)) := by
  have hh (r : ℕ) (hr : r ∈ range d) :
      (d.choose (r+1):ℝ) ≤ ((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 * ∑ g, paid w d (u g) := by
    have hr' := mem_range.mp hr
    have hk : w+(r+1) ∈ nodes w d := by simp only [nodes,mem_Ioc]; omega
    have hn := norm_sum_le (univ : Finset G) (fun g => u g (w+(r+1)))
    rw [hu.2.1 _ hk,norm_one] at hn
    refine (le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨H,hs,hc,hb⟩ := hu.2.2 g
    by_cases h' : w+(r+1) ∈ H
    · exact sparse (u g) hs hc hu.1 hb (by omega) hr' h'
    rw [hb _ (mem_insert_of_mem hk) h',norm_zero,mul_zero]
    have := paid_nn w d (u g)
    positivity
  have ha := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul] at ha
  have he := Nat.sum_range_choose d
  rw [sum_range_succ',Nat.choose_zero_right] at he
  refine le_trans (le_of_eq ?_) ha
  exact (sub_eq_iff_eq_add.mpr (by exact_mod_cast he.symm))

theorem recover_response {u : ℕ → 𝕜} (hi : i ∈ targets w) (R : ℕ → 𝕜[X]) :
    response (rest w d) u i = ∑ k ∈ grid w d, u k * (cleared w d i k (R k)).coeff 1 := by
  rw [← all_nodes,sum_union (disjoint w d)]
  have he (k) (hk : k ∈ targets w) : u k * (cleared w d i k (R k)).coeff 1 = 0 := by
    rw [branch,tangent]
    by_cases h : i=k
    · simp [h]
    rw [off h hk,mul_zero,zero_mul,mul_zero]
  rw [sum_eq_zero he,zero_add,response,Lagrange.interpolate_apply,eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  rw [exact_node hi hk,eval_mul,eval_C]
  rfl

#print axioms pooled
#print axioms recover_response
end
end GrowthPacking
