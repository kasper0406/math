import SmithRootRatio

/-! No cancellation at a singleton excitation in the preferred
probability flag. The weighted average of these three tests is exact. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {a : L → ℝ} {r : ℝ} (h : Fit a r)

def word (i j : L) : D := if j = i then 1 else 0

def tag (i : L) : Fin 4 := ⟨i.val,by omega⟩

theorem at_tag (i j : L) : form.ix j (tag i) = word i j := by
  simp [form,tag,word,show i.val ≠ 3 from by omega,Fin.val_inj,eq_comm]

theorem cases_tag (e : Fin 4) (h : e.val ≠ 3) : ∃ i : L, e = tag i :=
  ⟨⟨e.val,by omega⟩,rfl⟩

theorem supported (x : Ends own none → D) (hx : center (0:K) x ≠ 0) :
    ∃ i : L, ∀ j, x j = word i (middle.symm j) := by
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hn : e.val ≠ 3 := fun h => he (by simp [amps,h])
  obtain ⟨i,rfl⟩ := cases_tag e hn
  have hi : loc (tag i) = x := by_contra fun hh => he (by simp [hh])
  exact ⟨i,fun j => (congrFun hi.symm j).trans (at_tag _ _)⟩

theorem survives (U : L → Gauge K 2) (ha : ∀ i, SmithMixed.Adapted (prob h i) (U i).val)
    (i : L) : SmithMixed.act form (SmithMixed.Flag.Inseparable.coeff (0:K))
      (fun l => (U l).val) (word i) ≠ 0 := by
  have hz (j) : (U j).val 0 1 = 0 := by_contra fun hn =>
    (prob_gt h j).not_ge ((ha j).2 _ _ hn)
  have hc (j) : (U j).val 0 0 * (U j).val 1 1 ≠ 0 := by
    simpa [det_fin_two,hz] using (ha j).1
  unfold SmithMixed.act
  rw [sum_eq_single (tag i)]
  · refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun j _ => ?_)
    · simp [SmithMixed.Flag.Inseparable.coeff,tag,show i.val ≠ 3 from by omega]
    rw [at_tag]
    unfold word
    split
    · exact (mul_ne_zero_iff.mp (hc j)).2
    exact (mul_ne_zero_iff.mp (hc j)).1
  · intro e _ he
    by_cases h3 : e.val = 3
    · simp [SmithMixed.Flag.Inseparable.coeff,h3]
    obtain ⟨j,rfl⟩ := cases_tag e h3
    have hj : j ≠ i := fun h => he (congrArg tag h)
    rw [prod_eq_zero (mem_univ j) (by simp [at_tag,word,hj,hz]),mul_zero]
  simp

theorem average (z : L → D → ℝ) :
    (∑ i, odds (a i) r * ∑ j, z j (word i j)) = ∑ j, (prob h j).mean (z j) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (i) : odds (a i) r * z j (word i j) =
      odds (a i) r * z j 0 + if j = i then odds (a j) r * (z j 1 - z j 0) else 0 := by
    by_cases hh : j = i
    · subst i; simp [word]; ring
    simp [word,hh]
  simp only [he,sum_add_distrib,← sum_mul,h.total,one_mul,sum_ite_eq,mem_univ,ite_true]
  simp [Price.Law.mean,prob,D,Fin.sum_univ_succ]
  ring

theorem balanced :
    Balanced v (tables (0:Residue v) none) (fun i => prob h i.val.1) := by
  intro U hU z b hb
  rw [← Equiv.sum_comp middle]
  let w := fun i : L => z (middle i)
  change ∑ i, (prob h i).mean (w i) ≤ b
  rw [← average h w]
  have hw (i) : ∑ j, w j (word i j) ≤ b := by
    have he := survives h (fun i => U (middle i)) (fun i => hU (middle i)) i
    have hh := hb (0,fun j => word i (middle.symm j))
      ((central_act 0 U (word i)).trans_ne he)
    rw [← Equiv.sum_comp middle] at hh
    exact hh
  exact (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hw i) (h.odds_pos i).le)).trans_eq (by rw [← sum_mul,h.total,one_mul])

#print axioms balanced
end
end SmithGauge.InseparableStar.Root
