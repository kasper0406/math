import GrowthChannelCost

/-! A multiplication with a dot factor. The matched slices can have
different widths and different price tables. -/
namespace GrowthChannel
open Matrix GrowthAlignment GrowthSignal GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {U V I L : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I] [Fintype L]
local notation "n" => (Fintype.card I:ℝ)

variable (X : U → Matrix I I ℂ) (Y Z : U → V → Matrix (L × I) I ℂ)

def part (t : L) (u : U) (v : V) : Matrix I I ℂ :=
  of fun i j => Y u v (t,i) j

def charge := ∑ u, ∑ v, ‖X u‖ * ‖Y u v‖ * ‖Z u v‖

omit [Fintype U] [Fintype V] in
theorem pieces (u : U) (v : V) : ∑ t, ‖part Y t u v‖^2 = ‖Y u v‖^2 := by
  simp only [part,rowSquare,Fintype.sum_prod_type,of_apply]

theorem paid :
    ∑ t, GrowthSignal.total (price X (part Y t) (part Z t)) ≤ charge X Y Z := by
  unfold GrowthSignal.total GrowthSignal.row charge
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  simp only [price,growth,mul_assoc,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have he := sum_mul_sq_le_sq_mul_sq univ (fun t => ‖part Y t u v‖) (fun t => ‖part Z t u v‖)
  rw [pieces,pieces,← mul_pow] at he
  exact le_of_sq_le_sq he (by positivity)

theorem shared {d : L → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hd : ∀ t v, width (vector X (part Y t) (part Z t)) v ≤ d t)
    (hr : ∀ t, d t * (of (price X (part Y t) (part Z t)) : Matrix U V ℝ).rank ≤ k)
    (ht : ∀ t, exactTable X (part Y t) (part Z t)) :
    (Fintype.card L:ℝ)^2 * n^8 ≤ (charge X Y Z)^2 * k := by
  have he (t : L) : n^4 ≤ GrowthSignal.total (price X (part Y t) (part Z t)) * Real.sqrt k := by
    have hu : 0 ≤ GrowthSignal.total (price X (part Y t) (part Z t)) := by
      unfold GrowthSignal.total GrowthSignal.row price growth
      positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk]
    exact le_trans (le_of_eq (by ring))
      ((cost X _ _ (ht t) (hd t)).trans (mul_le_mul_of_nonneg_left (hr t) (sq_nonneg _)))
  have hh := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.sum_mul] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_right (paid X Y Z) (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hk] at hs
  exact le_trans (le_of_eq (by ring)) hs

#print axioms pieces
#print axioms paid
#print axioms shared
end
end GrowthChannel
