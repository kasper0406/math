import GrowthLensModes

/-! A window rigidity test. Leakage of a sparse candidate outside a chosen
window competes with the ordinary squared error inside the window. -/
namespace GrowthLens
open Matrix GrowthChord Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I K τ : Type*}
  [Fintype I] [Fintype K] [Fintype τ] [DecidableEq τ]

variable (Y : Matrix K τ 𝕜) (J : Finset τ) (H L : Matrix τ τ 𝕜)

def leak := ∑ i, ∑ j, if i ∈ J ∧ j ∈ J then 0 else energy Y H i j

def inside := ∑ i ∈ J, ∑ j ∈ J, ‖modes Y H i j‖^2

theorem inside_le : inside Y J H ≤ ‖H‖^2 := by
  rw [← modes_norm Y H]
  exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun j _ _ => sq_nonneg ‖modes Y H i j‖)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _)

theorem discrepancy {b : ℝ} (hb : ∀ i ∈ J, eig Y i ≤ b) :
    ‖Y*(L-H)*Yᴴ‖^2 ≤ b^2 * inside Y J (L-H) + 2 * leak Y J L + 2 * leak Y J H := by
  have he (f : τ → τ → ℝ) :
      ∑ i ∈ J, ∑ j ∈ J, f i j = ∑ i, ∑ j, if i ∈ J ∧ j ∈ J then f i j else 0 := by
    have h (i : τ) : (∑ j, if i ∈ J ∧ j ∈ J then f i j else 0) =
        if i ∈ J then ∑ j ∈ J, f i j else 0 := by
      by_cases hi : i ∈ J <;> simp [hi]
    simp only [h,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [energy_sum,inside,he,leak,leak]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i ∈ J ∧ j ∈ J
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,mul_zero,add_zero,add_zero,energy,sq b]
    have hn := eig_nn Y i
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb i h.1) (hb j h.2) (eig_nn Y j) (hn.trans (hb i h.1))) (sq_nonneg _)
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,mul_zero,zero_add,energy,energy,energy,
    show modes Y (L-H) = modes Y L - modes Y H from by
      rw [modes,modes,modes,Matrix.mul_sub,Matrix.sub_mul],Matrix.sub_apply]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (modes Y L i j) (modes Y H i j)) 2
  have h2 := sq_nonneg (‖modes Y L i j‖-‖modes Y H i j‖)
  have he' : ‖modes Y L i j - modes Y H i j‖^2 ≤ 2*‖modes Y L i j‖^2 + 2*‖modes Y H i j‖^2 := by
    linarith only [h1,h2]
  apply (mul_le_mul_of_nonneg_left he' (mul_nonneg (eig_nn Y i) (eig_nn Y j))).trans
  exact le_of_eq (by ring)

theorem leak_bound (W : Matrix τ I 𝕜) [DecidableEq I] {d : ℝ}
    (hw : (Y * W)ᴴ * (Y * W) = (d:𝕜) • 1) :
    leak Y J (W * Wᴴ) ≤ 2*d*(∑ i ∈ Jᶜ, eig Y i * mass Y W i) := by
  let L := W*Wᴴ
  let f := fun i j => if i ∈ J then 0 else energy Y L i j
  have hs : ∑ i, ∑ j, f i j = d*(∑ i ∈ Jᶜ, eig Y i * mass Y W i) := by
    have hu (i : τ) : ∑ j, f i j = if i ∈ J then 0 else d*(eig Y i * mass Y W i) := by
      by_cases h : i ∈ J
      · simp [f,h]
      simp only [f,h,ite_false,L,margin Y W hw]
    simp_rw [hu]
    rw [mul_sum,← sum_filter_of_ne (s:=univ) (p:=fun x => x ∈ Jᶜ)]
    · rw [filter_mem_eq_inter,univ_inter]
      exact sum_congr rfl fun _ hx => ite_eq_right (mem_compl.mp hx)
    intro x _ h
    exact mem_compl.mpr (fun hm => h (ite_eq_left hm))
  have hh (i j : τ) : (if i ∈ J ∧ j ∈ J then 0 else energy Y L i j) ≤ f i j + f j i := by
    have he : energy Y L j i = energy Y L i j := by
      simpa only [L,conjTranspose_mul,conjTranspose_conjTranspose] using energy_swap Y L i j
    unfold f
    rw [he]
    split_ifs <;> first | linarith only [energy_nn Y L i j] | grind
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hh i j
  simp only [sum_add_distrib] at h
  rw [hs,sum_comm (f:=fun i j => f j i),hs] at h
  exact h.trans_eq (by ring)

#print axioms discrepancy
#print axioms leak_bound
end
end GrowthLens
