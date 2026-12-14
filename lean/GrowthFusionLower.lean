import GrowthFusionUpper

/-! Spectral concentration versus the lower tail of the multiplicity
profile. The deficit accounts for the severity of each shortfall. -/
namespace GrowthFusion
open Matrix Finset GrowthShared
noncomputable section

variable {𝕜 G I J K : Type} [RCLike 𝕜] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype K] {χ : G → G → 𝕜}

def count (σ : I → J → K → G) (a : G) : ℝ :=
  ∑ i, ∑ j, ∑ k, if σ i j k = a then 1 else 0

def deficit (σ : I → J → K → G) (L : ℝ) :=
  ∑ a, max (L - count σ a) 0

theorem deficit_le (σ : I → J → K → G) (L : ℝ) (hL : 0 ≤ L)
    (E : Finset G) (hE : ∀ a, a ∉ E → L ≤ count σ a) :
    deficit σ L ≤ E.card * L := by
  calc
    _ ≤ ∑ a : G, if a ∈ E then L else 0 := by
      refine sum_le_sum fun a _ => ?_
      split
      · have : 0 ≤ count σ a := by
          exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
            sum_nonneg fun k _ => by split <;> norm_num
        exact max_le (by linarith) hL
      · exact max_le (sub_nonpos.mpr (hE a ‹_›)) le_rfl
    _ = _ := by simp

theorem by_count (σ : I → J → K → G) (f : G → 𝕜) :
    energy σ f = ∑ a, count σ a * ‖f a‖^2 := by
  calc
    _ = ∑ p : I × J × K, ∑ a, (if σ p.1 p.2.1 p.2.2 = a then (1:ℝ) else 0) * ‖f a‖^2 := by
      simp only [Fintype.sum_prod_type,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,energy]
    _ = _ := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type,count,sum_mul]

theorem Frame.peak (hc : Frame χ) (g : G → 𝕜) (B : Finset G)
    (hb : ∀ r, r ∉ B → g r = 0) (a : G) :
    ‖wave χ g a‖^2 ≤ (B.card : ℝ) * ∑ r, ‖g r‖^2 := by
  have hw : wave χ g a = ∑ r ∈ B, χ r a * g r := by
    exact (sum_subset (subset_univ B) fun r _ hr => by rw [hb r hr,mul_zero]).symm
  have hi : ∑ r, ‖g r‖^2 = ∑ r ∈ B, ‖g r‖^2 :=
    (sum_subset (subset_univ B) fun r _ hr => by simp [hb r hr]).symm
  rw [hi]
  have h : ‖wave χ g a‖ ≤ ∑ r ∈ B, (1:ℝ) * ‖g r‖ := by
    rw [hw]
    exact (norm_sum_le _ _).trans (by simp [hc.unit])
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun r => ‖g r‖)

theorem Frame.lower (hc : Frame χ) (σ : I → J → K → G) (L : ℝ)
    (g : G → 𝕜) (B : Finset G) (hb : ∀ r, r ∉ B → g r = 0) :
    (L * Fintype.card G - deficit σ L * B.card) * (∑ r, ‖g r‖^2) ≤
      energy σ (wave χ g) := by
  have hh : ∑ a, ‖wave χ g a‖^2 = (Fintype.card G : ℝ) * ∑ r, ‖g r‖^2 :=
    square (χ := fun x r => χ r x) id g Function.injective_id hc.rows
  rw [sub_mul,mul_assoc L,← hh,deficit,sum_mul,by_count,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (hc.peak g B hb a) (le_max_right (L-count σ a) 0)
  have h2 := mul_le_mul_of_nonneg_right (le_max_left (L-count σ a) 0)
    (sq_nonneg ‖wave χ g a‖)
  linarith

#print axioms Frame.lower
end
end GrowthFusion
