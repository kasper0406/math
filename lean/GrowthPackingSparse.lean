import GrowthPackingRecover

/-! A group can reweight the branches and cancel them before paying.
Exponential amplification survives when its support is small. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

def paid (w d : ℕ) (b : ℕ → 𝕜) : ℝ :=
  ∑ i ∈ targets w, ‖response (rest w d) b i‖

theorem paid_nn (w d : ℕ) (b : ℕ → 𝕜) : 0 ≤ paid w d b :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem sparse (b : ℕ → 𝕜) (hs : H ⊆ rest w d) (hc : H.card ≤ h)
    (hw : h ≤ w) (hb : ∀ j ∈ rest w d, j ∉ H → b j = 0)
    (hr : 0 < r) (hd : r ≤ d) (hk : w+r ∈ H) :
    (d.choose r : ℝ) * ‖b (w+r)‖ ≤
      ((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 * paid w d b := by
  let T := targets H.card
  let D := rest w d \ H
  have he : H ∪ D = rest w d := union_sdiff_of_subset hs
  have hu : Disjoint H D := disjoint_left.mpr fun _ hj h' => (mem_sdiff.mp h').2 hj
  have ht : T ⊆ targets w := fun i hi => by
    have := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨this.1,this.2.trans (hc.trans hw)⟩
  have ht' : Disjoint T D := (disjoint w d).mono ht sdiff_subset
  have hcard : H.card = T.card := by simp [T,targets]
  have hb' : ∀ j ∈ D, b j = 0 := fun j hj => hb j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  have hf := recover b hk hu ht' hcard hb'
  rw [he] at hf
  have hg (i) (hi : i ∈ T) :
      (d.choose r : ℝ) * ‖eval ((w+r:ℕ):𝕜) (cardPoly 𝕜 (T ∪ D) i)‖ ≤
        ((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 := by
    obtain ⟨h0,h1⟩ := mem_Ioc.mp (ht hi)
    have h2 := exterior 𝕜 hr hd h1
    have h3 := cancel 𝕜 hk hi hu ht'
    rw [he] at h3
    have h4 : (d.choose r : ℝ) ≤ (i:ℝ) * d.choose r :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h0)
    refine (mul_le_mul_of_nonneg_right (h4.trans h2) (norm_nonneg _)).trans ?_
    rw [mul_assoc,h3,pow_two]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hj (j) (hj : j ∈ H) : j ≤ w+d := by
      have := hs hj
      simp only [rest,nodes,mem_insert,mem_Ioc] at this
      omega
    exact mul_le_mul (small_basis 𝕜 hk hc (show i ≤ w+d by omega) hj)
      (small_basis 𝕜 hi (hcard ▸ hc) (show w+r ≤ w+d by omega)
        (fun j hj => (mem_Ioc.mp (ht hj)).2.trans (Nat.le_add_right _ _)))
      (norm_nonneg _) (overhead_nn _ _)
  rw [hf]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  unfold paid
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (sum_le_sum (s:=T) (g:=fun i => ((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 *
    ‖response (rest w d) b i‖) ?_).trans (sum_le_sum_of_subset_of_nonneg ht
      (fun _ _ _ => by positivity))
  intro i hi
  rw [norm_mul,mul_comm ‖response _ _ _‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg i hi) (norm_nonneg _)

#print axioms sparse
end
end GrowthPacking
