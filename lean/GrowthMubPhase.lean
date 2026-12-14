import GrowthMubDefs
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Quadratic phases over a finite field and the transition expansion. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)

def chirp (t : K × K) (x : K) := χ (t.1*x^2 + t.2*x) / (Real.sqrt n : ℂ)
def freq (e : K × K) := (e.1^2-e.2^2,e.1-e.2)
def weight (u : K → ℂ) (e : K × K) := star (u e.1) * u e.2
def phase (t e : K × K) := χ (t.1 * (freq e).1 + t.2 * (freq e).2)
def score (u : K → ℂ) (t : K × K) := ∑ e, weight u e * phase χ t e

theorem mul_star (v : ℂ) : v * star v = ((‖v‖^2:ℝ):ℂ) := by
  rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]

theorem diff (x y : K) : χ x * star (χ y) = χ (x - y) := by
  rw [Complex.star_def,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_eq_add_neg]

theorem size (t : K × K) (x : K) : ‖chirp χ t x‖^2 = 1/n := by
  simp only [chirp,norm_div,AddChar.norm_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem card_pos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos

theorem unit (t : K × K) : ∑ x, ‖chirp χ t x‖^2 = 1 := by
  have hn := card_pos (K:=K)
  simp only [size,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem point (t : K × K) (x y : K) :
    chirp χ t x * star (chirp χ t y) * (n:ℂ) = phase χ t (x,y) := by
  have hr : (Real.sqrt n : ℂ)^2 = (n:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K) : 0 ≤ n)
  have hn : (Real.sqrt n : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (card_pos (K:=K))).ne'
  unfold chirp phase freq
  rw [star_div₀,show star ((Real.sqrt n):ℂ) = Real.sqrt n by simp,
    div_mul_div_comm,← pow_two,← hr,div_mul_cancel₀ _ (pow_ne_zero _ hn),diff]
  congr 1
  dsimp
  ring

theorem expand (u : K → ℂ) (t : K × K) :
    (transition u (chirp χ t):ℂ) * (n:ℂ) = score χ u t := by
  rw [transition,← mul_star,star_sum,sum_mul,sum_mul,score,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [star_mul,star_star,← point]
  unfold weight
  dsimp
  ring

#print axioms unit
#print axioms expand
end
end GrowthMub
