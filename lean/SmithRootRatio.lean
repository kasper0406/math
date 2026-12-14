import SmithOverlapStage

/-! The W star. A common bond ratio r determines the desired
probability of a one on each leaf, with sum one across the leaves. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

def odds (a r : ℝ) := r ^ a / (1 + r ^ a)

structure Fit (a : L → ℝ) (r : ℝ) : Prop where
  positive : ∀ i, 0 < a i
  pos : 0 < r
  lt : r < 1
  total : ∑ i, odds (a i) r = 1

def objective (a : L → ℝ) (r : ℝ) :=
  -Real.log r + ∑ i, Real.log (1 + r ^ (a i)) / a i

theorem exists_fit (a : L → ℝ) (ha : ∀ i, 0 < a i) : ∃ r : ℝ, Fit a r := by
  let f := fun t : ℝ => ∑ i, odds (a i) t
  have hc : ContinuousOn f (Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hr := Real.continuous_rpow_const (ha i).le
    exact hr.continuousOn.div (continuousOn_const.add hr.continuousOn) (fun t ht =>
      (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg ht.1 _)).ne')
  have h0 : f 0 < 1 := by simp [f,odds,fun i => Real.zero_rpow (ha i).ne']
  have h1 : 1 < f 1 := by norm_num [f,odds,L,Fin.sum_univ_succ]
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc zero_le_one hc
    (show (1:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  exact ⟨r,ha,hr.lt_of_ne (by rintro rfl; exact h0.ne he),
    hr'.lt_of_ne (by rintro rfl; exact h1.ne he.symm),he⟩

variable {a : L → ℝ} {r : ℝ}

theorem Fit.odds_pos (h : Fit a r) (i : L) : 0 < odds (a i) r := by
  have ht := Real.rpow_pos_of_pos h.pos (a i)
  exact div_pos ht (by linarith)

theorem Fit.odds_lt (h : Fit a r) (i : L) : odds (a i) r < 1 / 2 := by
  have ht := Real.rpow_pos_of_pos h.pos (a i)
  have he := Real.rpow_lt_one h.pos.le h.lt (h.positive i)
  unfold odds
  exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

def prob (h : Fit a r) (i : L) : Price.Law D where
  w j := if j = 0 then 1 - odds (a i) r else odds (a i) r
  nn j := by split <;> linarith [h.odds_pos i,h.odds_lt i]
  total := by simp [D,Fin.sum_univ_succ]

theorem prob_gt (h : Fit a r) (i : L) : (prob h i).w 1 < (prob h i).w 0 := by
  simp [prob]
  linarith [h.odds_lt i]

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

def ratio (t : Kˣ) (_ : L) : D → K := fun j => if j = 0 then 1 else (t : K)

theorem gibbs (h : Fit a r) (t : Kˣ) (ht : (v (t:K) : ℝ) = r) (i : L) :
    Gibbs v (a i) (ratio t i) (prob h i) := by
  intro j
  have he := Real.rpow_pos_of_pos h.pos (a i)
  fin_cases j <;> simp [prob,odds,ratio,D,Fin.sum_univ_succ,ht]
  field_simp
  ring

#print axioms exists_fit
#print axioms gibbs
end
end SmithGauge.InseparableStar.Root
