import GrowthGridDense

/-! A sharper coefficient bound for separate real branches.
There is no upper bound on the number of grid nodes here. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {S A : Finset ℝ} {i k : ℝ} {w h d r : ℕ}

theorem real_factor (hi : i ∉ S) (k : ℝ) :
    segment S i k = C (∏ j ∈ S, (i-j)) * poly (fun j => (k-i)/(i-j)) S := by
  rw [segment,product,poly,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hn : i-j ≠ 0 := sub_ne_zero.mpr (fun h => hi (h ▸ hj))
  rw [line,mul_add,mul_one,← mul_assoc,← map_mul,mul_div_cancel₀ _ hn,add_comm]

theorem real_peak (hs : A ⊆ S) (hi : i ∈ A) (hk : k ∈ A) (hne : i ≠ k)
    (hd : ∀ j ∈ A, |i-j| ≤ |k-i|)
    (hc : |∏ j ∈ rest S i k, (k-j)| ≤ |∏ j ∈ rest S i k, (i-j)|) :
    ∃ r ≤ A.card-2, (2:ℝ)^(A.card-2) ≤ ((↑(A.card-2:ℕ):ℝ)+1)^2 * (jet S i k r)^2 := by
  let T := rest A i k
  let E := rest S i k
  let f (j : ℝ) := (k-i)/(i-j)
  have he : T ⊆ E := erase_subset_erase _ (erase_subset_erase _ hs)
  have hi' : i ∉ E := notMem_erase _ _
  have hf (j : ℝ) (hj : j ∈ T) : 1 ≤ (f j)^2 := by
    have hg : i-j ≠ 0 := sub_ne_zero.mpr (fun h => hi' (h ▸ he hj))
    rw [← sq_abs,show f j = _ from rfl,abs_div]
    exact one_le_pow₀ ((one_le_div (abs_pos.mpr hg)).mpr (hd j (mem_erase.mp
      (mem_erase.mp hj).2).2))
  obtain ⟨r,hr,h1⟩ := peak f he hf
  have ht : T.card = A.card-2 := rest_card hi hk hne
  rw [ht] at hr h1
  refine ⟨r,hr,h1.trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _))⟩
  have hp : 0 < |∏ j ∈ E, (k-j)| := by
    refine abs_pos.mpr (prod_ne_zero_iff.mpr fun j hj => ?_)
    exact sub_ne_zero.mpr (mem_erase.mp (mem_erase.mp hj).2).1.symm
  have h2 := jet_mul (hs hi) hne r
  rw [real_factor hi' k,coeff_C_mul] at h2
  have h3 := congrArg abs h2
  rw [abs_mul,abs_mul] at h3
  apply le_of_mul_le_mul_right _ hp
  rw [h3,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem real_grid (hs : A ⊆ S) (ha : 2 ≤ A.card) :
    ∃ i ∈ A, ∃ k ∈ A, i ≠ k ∧ ∃ r ≤ A.card-2,
      (2:ℝ)^(A.card-2) ≤ ((↑(A.card-2:ℕ):ℝ)+1)^2 * (jet S i k r)^2 := by
  obtain ⟨a,ha',b,hb,hne⟩ := one_lt_card.mp ha
  have hn : A.Nonempty := ⟨a,ha'⟩
  let i := A.min' hn
  let k := A.max' hn
  have hi : i ∈ A := A.min'_mem hn
  have hk : k ∈ A := A.max'_mem hn
  have hl (x) (hx : x ∈ A) : i ≤ x := A.min'_le x hx
  have hu (x) (hx : x ∈ A) : x ≤ k := A.le_max' x hx
  have h : i ≠ k := fun he => hne (by linarith only [he,hl a ha',hu a ha',hl b hb,hu b hb])
  rcases le_total |∏ j ∈ rest S i k, (k-j)| |∏ j ∈ rest S i k, (i-j)| with hc|hc
  · refine ⟨i,hi,k,hk,h,real_peak hs hi hk h (fun j hj => ?_) hc⟩
    exact abs_le.mpr (by constructor <;> linarith only [le_abs_self (k-i),hl j hj,hu j hj])
  rw [rest_rev S i k] at hc
  refine ⟨k,hk,i,hi,h.symm,real_peak hs hk hi h.symm (fun j hj => ?_) hc⟩
  rw [abs_sub_comm i k]
  exact abs_le.mpr (by constructor <;> linarith only [le_abs_self (k-i),hl j hj,hu j hj])

#print axioms real_peak
#print axioms real_grid
end
end GrowthGrid
