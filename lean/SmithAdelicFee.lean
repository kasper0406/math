import SmithSupportInf

/-! Aggregating local log spectra by prefix inequalities, without
separately optimizing probabilities or normalizing the total place mass. -/
namespace SmithGauge.Adelic
open Finset SmithVariation
open scoped NNReal
noncomputable section

variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)

variable {n : ℕ} (X : Ω → ℕ → ℝ) (L : ℕ → ℝ)

/-- The target log list L is sorted and its prefix sums are dominated
by the sums of the corresponding local prefixes. -/
def Prefix (n : ℕ) (μ : Ω → ℝ) (X : Ω → ℕ → ℝ) (L : ℕ → ℝ) :=
  (∀ i, i+1 < n → L (i+1) ≤ L i) ∧
  ∀ k ≤ n, ∑ i ∈ range k, L i ≤ ∑ v, μ v * ∑ i ∈ range k, X v i

theorem fee_average (hn : 0 < n) (w : ℝ) (hw : 0 < w)
    (hμ : ∀ v, 0 ≤ μ v) (hs : ∑ v, μ v = 1) (hp : Prefix n μ X L) :
    fee n w L ≤ ∑ v, μ v * fee n w (X v) := by
  let f := weight n (1/w) L
  let d := fun i => (∑ v, μ v * X v i) - L i
  have hw' : 0 < 1 / w := by positivity
  have hd := TreeSmith.weightedNonneg n f d (by simp [f,weight])
    (weightOrder hn hw' L hp.1).1 (by
      intro i hi _
      unfold d
      rw [sum_sub_distrib,sum_comm,sub_nonneg]
      simp only [← mul_sum]
      exact hp.2 (i+1) hi)
  have he (i) : f i * d i = ∑ v, μ v * (f i * (X v i - L i)) := by
    unfold d
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun v _ => mul_left_comm _ _ _
  simp only [he] at hd
  rw [sum_comm] at hd
  simp only [← mul_sum] at hd
  have hu : 0 ≤ ∑ v, μ v * (fee n w (X v)-fee n w L) :=
    hd.trans (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (SmithTangent.supporting hn hw' L (X v)) (hμ v))
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,sub_nonneg] using hu

def logBill (n : ℕ) (w l : ℝ) (Y : ℕ → ℝ) :=
  w * Real.log (∑ i ∈ range n, Real.exp (l * Y i / w))

theorem fee_bill (w l : ℝ) (hw : 0 < w) (Y : ℕ → ℝ) :
    fee n w (fun i => l * Y i) = logBill n w l Y := by
  simp only [fee,logBill,show ∀ z : ℝ, 1/w*(l*z)=l*z/w by intro; ring]
  field_simp

theorem aggregate (hn : 0 < n) (w l : ℝ) (hw : 0 < w) (hl : 0 < l)
    (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v) (hp : Prefix n μ X L) :
    (∑ v, μ v) * logBill n w (l/(∑ v, μ v)) L ≤ ∑ v, μ v * logBill n w l (X v) := by
  let M := ∑ v, μ v
  let ν := fun v => μ v / M
  have hν (v) : 0 ≤ ν v := div_nonneg (hμ v) hs.le
  have hν' : ∑ v, ν v = 1 := by
    simp only [ν,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  have pp : Prefix n ν (fun v i => l*X v i) (fun i => l/M * L i) := by
    refine ⟨fun i hi => mul_le_mul_of_nonneg_left (hp.1 i hi) (div_pos hl hs).le,?_⟩
    intro k hk
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hp.2 k hk) (div_pos hl hs).le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    unfold ν
    ring
  have hh := fee_average ν _ _ hn w hw hν hν' pp
  simp only [fee_bill _ _ hw] at hh
  refine (mul_le_mul_of_nonneg_left hh hs.le).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change M * (μ v / M * _) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (show M ≠ 0 from hs.ne')]

end
end SmithGauge.Adelic
