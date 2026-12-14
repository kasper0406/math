import SmithRootRegular

/-! The W value is the maximum weighted sum of binary entropies
on the three-point simplex, with natural logs and including zero weights
of the candidate distribution. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

open Price Real

def binary (x : ℝ) := (1-x) * (-log (1-x)) + x * (-log x)

def score (u : L → ℝ) (q : Law L) := ∑ i, u i * binary (q.w i)

variable {a : L → ℝ} {r : ℝ} (h : Fit a r)

def optimal : Law L where
  w i := odds (a i) r
  nn i := (h.odds_pos i).le
  total := h.total

theorem two_logs (i : L) (x : ℝ) :
    (1-x) * (-log ((prob h i).w 0)) + x * (-log ((prob h i).w 1)) =
      log (1 + r ^ a i) - x * a i * log r := by
  have ht := Real.rpow_pos_of_pos h.pos (a i)
  have he : (prob h i).w 0 = 1 / (1 + r ^ a i) := by
    simp [prob,odds]
    field_simp
    ring
  have hf : (prob h i).w 1 = r ^ a i / (1 + r ^ a i) := by simp [prob,odds]
  rw [he,hf,log_div one_ne_zero (by positivity),log_div ht.ne' (by positivity),
    Real.log_rpow h.pos,log_one]
  ring

include h in
theorem binary_eq (i : L) :
    binary (odds (a i) r) = log (1 + r ^ a i) - odds (a i) r * a i * log r := by
  simpa only [prob,ite_true,one_ne_zero,ite_false,binary] using two_logs h i (odds (a i) r)

include h in
theorem binary_bound (q : Law L) (i : L) :
    binary (q.w i) ≤ log (1 + r ^ a i) - q.w i * a i * log r := by
  have hu : q.w i ≤ 1 :=
    (single_le_sum (f := q.w) (fun j _ => q.nn j) (mem_univ i)).trans_eq q.total
  let p : Law D := {
    w := fun j => if j = 0 then 1 - q.w i else q.w i
    nn := fun j => by split; exact sub_nonneg.mpr hu; exact q.nn i
    total := by simp [D,Fin.sum_univ_succ] }
  have hx (j) : 0 < (prob h i).w j := by
    simp only [prob]
    split <;> linarith [h.odds_lt i,h.odds_pos i]
  rw [← two_logs h]
  have hk := Law.gibbs p (prob h i) (fun j _ => hx j)
  simp [Law.H,Law.mean,p,Fin.sum_univ_succ,D] at hk
  unfold binary
  linarith

variable {u : L → ℝ} {l : ℝ}

theorem dual_sum (hu : ∀ i, 0 < u i) (hl : 0 < l) (q : Law L) (r : ℝ) :
    (∑ i, u i * (log (1 + r ^ (l/u i)) - q.w i * (l/u i) * log r)) =
      l * objective (fun i => l/u i) r := by
  have he (i) : u i * (log (1 + r ^ (l/u i)) - q.w i * (l/u i) * log r) =
      l * (log (1 + r ^ (l/u i)) / (l/u i)) - q.w i * (l * log r) := by
    have hi := hu i
    field_simp
  simp only [he,sum_sub_distrib,← sum_mul,← mul_sum,q.total,one_mul,objective]
  ring

theorem greatest (hu : ∀ i, 0 < u i) (hl : 0 < l) (h : Fit (fun i => l/u i) r) :
    IsGreatest (Set.range (score u)) (l * objective (fun i => l/u i) r) := by
  constructor
  · refine ⟨optimal h,?_⟩
    rw [← dual_sum hu hl (optimal h)]
    exact sum_congr rfl fun i _ => congrArg (u i * ·) (binary_eq h i)
  rintro _ ⟨q,rfl⟩
  rw [← dual_sum hu hl q]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (binary_bound h q i) (hu i).le

theorem score_max (u : L → ℝ) (hu : ∀ i, 0 < u i) :
    ∃ c : ℝ, IsGreatest (Set.range (score u)) c ∧
      ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0), DenseLengths v →
        ∀ l : ℝ, 0 < l → treePrice v own (funVal (0:K)) u l = ↑c := by
  obtain ⟨r,h⟩ := exists_fit (fun i => 1/u i) (fun i => one_div_pos.mpr (hu i))
  refine ⟨_,greatest hu one_pos h,?_⟩
  intro K _ v hv l hl
  obtain ⟨s,hs⟩ := exists_fit (fun i => l/u i) (fun i => div_pos hl (hu i))
  rw [W_price v u l hv hs,(greatest hu hl hs).unique (greatest hu one_pos h)]

#print axioms greatest
#print axioms score_max
end
end SmithGauge.InseparableStar.Root
