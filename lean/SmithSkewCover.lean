import SmithSkewSplit

/-! Convex hull of the nonempty vertex subsets of the Boolean cube,
expressed by the corresponding dual inequality. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}

theorem cover (w a b : L → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (ht : 1 ≤ ∑ i, w i) {c : ℝ} (hc : ∀ S : Finset L, S.Nonempty →
      c ≤ ∑ i, if i ∈ S then a i else b i) :
    c ≤ ∑ i, (w i * a i + (1-w i) * b i) := by
  let S := univ.filter (fun i => a i ≤ b i)
  by_cases h : S.Nonempty
  · refine (hc S h).trans (sum_le_sum fun i _ => ?_)
    simp only [S,mem_filter,mem_univ,true_and]
    split
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr ‹a i ≤ b i›)]
    nlinarith only [mul_nonneg (hw i) (sub_nonneg.mpr (not_le.mp ‹¬a i ≤ b i›).le)]
  have he (i) : b i ≤ a i :=
    le_of_not_ge fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hf (i) : c ≤ (∑ j, b j) + (a i-b i) := by
    refine (hc {i} (singleton_nonempty i)).trans_eq ?_
    have hh j : (if j ∈ ({i}:Finset L) then a j else b j) =
        b j + if j=i then a i-b i else 0 := by
      by_cases hj : j=i
      · simp [hj]
      simp [hj]
    simp only [hh,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  let r := max (c - ∑ j,b j) 0
  have hh (i) : r ≤ a i-b i :=
    max_le (by linarith only [hf i]) (sub_nonneg.mpr (he i))
  have hr : r ≤ ∑ i, w i * (a i-b i) := by
    refine le_trans (le_mul_of_one_le_left (le_max_right _ _) ht) ?_
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i)
  have he' (i) : w i * a i + (1-w i)*b i = b i + w i * (a i - b i) := by ring
  simp_rw [he',sum_add_distrib]
  linarith only [hr,show c-∑ j,b j ≤ r from le_max_left _ _]

#print axioms cover
end
end SmithMixed.Flag.Joint.Skew
