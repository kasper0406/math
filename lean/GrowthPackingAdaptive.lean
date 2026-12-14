import GrowthPackingProbe

/-! Recombination weights may change with the target. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}
variable {G τ : Type*} [Fintype G] [Fintype τ]

def Adaptive (w d h : ℕ) (u : G → ℕ → ℕ → 𝕜) :=
  h ≤ w ∧ ∀ i ∈ targets w, (∀ k ∈ nodes w d, ∑ g, u g i k = 1) ∧
    ∀ g, ∃ H ⊆ grid w d, H.card ≤ h ∧ ∀ j ∈ grid w d, j ∉ H → u g i j = 0

def action (w d i : ℕ) (v : ℕ → 𝕜) (P : 𝕜[X]) :=
  ∑ j ∈ grid w d, v j * ((((j:𝕜)-i) * eval (j:𝕜) P) *
    eval (i:𝕜) (derivative (cardPoly 𝕜 (grid w d) j)))

def Limited (w d h i : ℕ) (v : ℕ → 𝕜) (z : ℝ) :=
  0 ≤ z ∧ ∀ P : 𝕜[X], P.natDegree < w →
    (∀ j ∈ targets w, ‖eval (j:𝕜) P‖ ≤ overhead (w+d) h ^ 2) →
    ‖action w d i v P‖ ≤ overhead (w+d) h ^ 2 * z

theorem adaptive_node {u : G → ℕ → ℕ → 𝕜} (hu : Adaptive w d h u)
    {z : G → ℕ → ℝ} (hz : ∀ i ∈ targets w, ∀ g, Limited w d h i (u g i) (z g i))
    (hw : 0 < w) (hr : 0 < r) (hd : r ≤ d) :
    ∃ i ∈ targets w, (d.choose r : ℝ) ≤
      ((w+d:ℕ):ℝ) * (overhead (w+d) h ^ 2 * ∑ g, z g i) := by
  let k := w+r
  have ha : (targets w).Nonempty := ⟨w,mem_Ioc.mpr ⟨hw,le_rfl⟩⟩
  obtain ⟨i,hi,hm⟩ := (targets w).exists_min_image
    (fun j => ‖eval (k:𝕜) (cardPoly 𝕜 (targets w) j)‖) ha
  have hk : k ∈ nodes w d := by simp only [k,nodes,mem_Ioc]; omega
  have hk' : k ∈ grid w d := by simp only [k,grid,mem_range]; omega
  refine ⟨i,hi,?_⟩
  have hn := norm_sum_le (univ : Finset G) (fun g => u g i k)
  rw [(hu.2 i hi).1 k hk,norm_one] at hn
  refine (le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  obtain ⟨H,hs,hc,hb⟩ := (hu.2 i hi).2 g
  by_cases h' : k ∈ H
  · obtain ⟨P,hP,hval,hkill,hbd⟩ := probe (𝕜:=𝕜) (w:=w) (i:=i) hm h' (by unfold k; omega)
      hs hc hu.1
    have hh := (hz i hi g).2 P hP hbd
    have he : action w d i (u g i) P =
        u g i k * eval (i:𝕜) (cardPoly 𝕜 (rest w d) k) := by
      rw [action,sum_eq_single k]
      · rw [hval]
        have h1 := complement (𝕜:=𝕜) (disjoint w d) hi (mem_insert_of_mem hk)
        rw [all_nodes] at h1
        exact congrArg (u g i k * ·) h1
      · intro j hj hjk
        by_cases ht : j ∈ H
        · rw [hkill j ht hjk,mul_zero,zero_mul,mul_zero]
        rw [hb j hj ht,zero_mul]
      exact fun he => (he hk').elim
    rw [he,norm_mul] at hh
    have h2 := exterior 𝕜 hr hd (mem_Ioc.mp hi).2
    have h3 : (d.choose r : ℝ) ≤ (i:ℝ) * d.choose r :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (mem_Ioc.mp hi).1)
    refine (mul_le_mul_of_nonneg_right (h3.trans h2) (norm_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm ‖eval _ _‖]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  rw [hb k hk' h',norm_zero,mul_zero]
  have := (hz i hi g).1
  positivity

#print axioms adaptive_node
end
end GrowthPacking
