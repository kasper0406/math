import GrowthSignalDelete

/-! A price table bounded by a product law can be regularized by adding
one copy of that law. This controls the score even after deleting cells. -/
namespace GrowthSignal
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {U V I 𝕜 : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I] [RCLike 𝕜]

theorem smooth_score (w : U → V → ℝ) (p : U → ℝ) (q : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hs : ∑ i, p i = 1) (ht : ∑ j, q j = 1)
    {G K : ℝ} (hg : 0 < G) (hk : 0 ≤ K) (hw : ∀ i j, 0 ≤ w i j)
    (hb : total w ≤ G) (hm : ∀ i j, w i j ≤ K * (G*p i*q j)) :
    let a := fun i j => w i j + G*p i*q j
    total a ≤ 2*G ∧ score a ≤ 2*(K+1) := by
  intro a
  have ha (i j) : 0 ≤ a i j := add_nonneg (hw i j)
    (mul_nonneg (mul_nonneg hg.le (hp i)) (hq j))
  have hr (i) : G*p i ≤ row a i := by
    have hh : ∑ j, G*p i*q j ≤ row a i :=
      sum_le_sum fun j _ => le_add_of_nonneg_left (hw i j)
    rwa [← Finset.mul_sum,ht,mul_one] at hh
  have hc (j) : G*q j ≤ col a j := by
    have hh : ∑ i, G*p i*q j ≤ col a j :=
      sum_le_sum fun i _ => le_add_of_nonneg_left (hw i j)
    rwa [← Finset.sum_mul,← Finset.mul_sum,hs,mul_one] at hh
  have hx : total a ≤ 2*G := by
    unfold total row at *
    simp only [a,sum_add_distrib,← Finset.mul_sum,hs,ht,mul_one]
    linarith
  refine ⟨hx,?_⟩
  have hu (i j) : (a i j)^2 / (row a i * col a j) ≤ (K+1)/G * a i j := by
    have hv : a i j ≤ (K+1)/G * (row a i * col a j) := by
      calc
        _ ≤ K*(G*p i*q j) + G*p i*q j := add_le_add_left (hm i j) _
        _ = (K+1)/G * (G*p i*(G*q j)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (hr i) (hc j) (mul_nonneg hg.le (hq j))
            ((mul_nonneg hg.le (hp i)).trans (hr i))) (by positivity)
    have hz := mul_nonneg ((mul_nonneg hg.le (hp i)).trans (hr i))
      ((mul_nonneg hg.le (hq j)).trans (hc j))
    rcases hz.eq_or_lt with he|he
    · rw [← he,div_zero]
      exact mul_nonneg (by positivity) (ha _ _)
    rw [div_le_iff₀ he,sq,mul_right_comm]
    exact mul_le_mul_of_nonneg_left hv (ha i j) |>.trans_eq (by ring)
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hu i j
  simp only [← Finset.mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (K+1)/G)).trans_eq
    (by field_simp))

local notation "n" => (Fintype.card I:ℝ)

/-- A substantial total coefficient norm must be discarded when the retained
table is dominated by a low multiple of any independent price law. -/
theorem tail (X : U → Matrix I I 𝕜) (Y Z : V → Matrix I I 𝕜)
    (d a : U → V → 𝕜) (w : U → V → ℝ)
    (hd : resolves X Y Z d 1)
    (hw : ∀ i j, ‖a i j‖ * growth (X i) (Y j) (Z j) ≤ w i j)
    (p : U → ℝ) (q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hs : ∑ i, p i = 1) (ht : ∑ j, q j = 1)
    {G K : ℝ} (hg : 0 < G) (hk : 0 ≤ K)
    (hb : total w ≤ G) (hm : ∀ i j, w i j ≤ K * (G*p i*q j))
    {t : ℝ} (hit : 0 < t) :
    n^3 ≤ n*(2*G)/t + Real.sqrt (2*G)*Real.sqrt t*Real.sqrt (2*(K+1))
      + ∑ i, ∑ j, ‖d i j - a i j‖ * growth (X i) (Y j) (Z j) := by
  let v i j := w i j + G*p i*q j
  have he (i j) : 0 ≤ w i j := le_trans (by unfold growth; positivity) (hw i j)
  obtain ⟨hl,hu⟩ := smooth_score w p q hp hq hs ht hg hk he hb hm
  have hv (i j) : w i j ≤ v i j :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hg.le (hp i)) (hq j))
  refine (altered X Y Z d a v hd (fun i j => (hw i j).trans (hv i j)) hit).trans ?_
  change total v ≤ _ at hl
  change score v ≤ _ at hu
  gcongr

#print axioms smooth_score
#print axioms tail
end
end GrowthSignal
