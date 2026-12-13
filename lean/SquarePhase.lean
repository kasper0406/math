import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact scalar minimization and uniqueness for the hypergraph example. -/
namespace SquarePhase
open Real Set
noncomputable section

def cost (ρ x : ℝ) : ℝ := √(1+x^2) + ρ*(1-x)

def phase (ρ : ℝ) : ℝ :=
  if 2*ρ^2 ≤ 1 then ρ + √(1-ρ^2) else √2

def minimizer (ρ : ℝ) : ℝ :=
  if 2*ρ^2 ≤ 1 then ρ/√(1-ρ^2) else 1

/-- A sharp affine lower bound on the Euclidean norm. -/
lemma support {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hu : a^2+b^2=1) :
    a + b*x ≤ √(1+x^2) ∧ (a + b*x = √(1+x^2) ↔ b=a*x) := by
  have hn : 0 ≤ a + b*x := by positivity
  have hs : 0 ≤ √(1+x^2) := sqrt_nonneg _
  have hid : (√(1+x^2))^2 = (a+b*x)^2 + (b-a*x)^2 := by
    rw [sq_sqrt (by positivity)]
    linarith [congrArg (fun y : ℝ => y * (1+x^2)) hu]
  refine ⟨by nlinarith [sq_nonneg (b-a*x)], ?_⟩
  constructor
  · intro h
    rw [← h] at hid
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro h
    rw [sub_eq_zero.mpr h] at hid
    nlinarith

lemma minimizer_mem {ρ : ℝ} (hρ : 0 ≤ ρ) : minimizer ρ ∈ Icc (0:ℝ) 1 := by
  unfold minimizer
  split
  next h =>
    have hp : 0 < √(1-ρ^2) := sqrt_pos.2 (by linarith)
    have he := sq_sqrt (show 0 ≤ 1-ρ^2 by linarith)
    refine ⟨div_nonneg hρ hp.le, (div_le_iff₀ hp).2 ?_⟩
    nlinarith
  next => exact ⟨zero_le_one,le_rfl⟩

/-- On the unit interval the optimizer is unique, including at the breakpoint. -/
theorem phaseBound {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Icc (0:ℝ) 1) :
    phase ρ ≤ cost ρ x ∧ (phase ρ = cost ρ x ↔ x = minimizer ρ) := by
  obtain ⟨hx0, hx1⟩ := hx
  unfold phase cost minimizer
  by_cases h : 2*ρ^2 ≤ 1
  · rw [ite_eq_left h, ite_eq_left h]
    have hp : 0 < √(1-ρ^2) := sqrt_pos.2 (by linarith)
    have he := sq_sqrt (show 0 ≤ 1-ρ^2 by linarith)
    obtain ⟨hl,hh⟩ := support hp.le hρ hx0 (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hp.ne', mul_comm x, eq_comm (a:=√(1-ρ^2) * x), ← hh]
    constructor <;> intro H <;> linarith
  · rw [ite_eq_right h, ite_eq_right h]
    have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn : 0 ≤ √2 / 2 := by positivity
    obtain ⟨hl,hh⟩ := support hn hn hx0 (by linarith)
    have hm : √2 / 2 < ρ := by nlinarith
    have hc := mul_le_mul_of_nonneg_right hm.le (sub_nonneg.mpr hx1)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro he
      by_contra he'
      have ht := mul_lt_mul_of_pos_right hm (sub_pos.mpr (hx1.lt_of_ne he'))
      linarith
    · rintro rfl
      norm_num

/-- The asserted value is the attained minimum of the image of the whole interval. -/
theorem phaseMinimum {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsLeast (cost ρ '' Icc (0:ℝ) 1) (phase ρ) := by
  have hm := minimizer_mem hρ
  refine ⟨⟨minimizer ρ, hm, ((phaseBound hρ hm).2.mpr rfl).symm⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (phaseBound hρ hx).1

lemma breakpoint {ρ : ℝ} (hρ : 0 ≤ ρ) : 2*ρ^2 ≤ 1 ↔ ρ ≤ 1/√2 := by
  have hp : 0 < √(2:ℝ) := by positivity
  have he : (ρ*√2)^2 = 2*ρ^2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  rw [le_div_iff₀ hp]
  constructor <;> intro h <;> nlinarith [mul_nonneg hρ hp.le]

/-- Necessary rank exponent for a score bounded by the square curve.
Here y is twice the normalized score minus one. -/
theorem inverseBound {ρ y : ℝ} (hρ : 0 ≤ ρ) (hy : y ≤ phase ρ) :
    (y - √(2 - y^2)) / 2 ≤ ρ := by
  have hn := sqrt_nonneg (2 - y^2)
  by_cases h : y ≤ 2*ρ
  · linarith
  have hu := (phaseBound hρ (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)).1
  norm_num [cost] at hu
  have hs := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hc : y^2 ≤ 2 := by nlinarith [sq_le_sq' (show -√2 ≤ y by linarith [sqrt_nonneg (2:ℝ)]) (hy.trans hu)]
  have hb : 2*ρ^2 ≤ 1 := by nlinarith
  rw [phase, ite_eq_left hb] at hy
  have ha := sq_sqrt (show 0 ≤ 1-ρ^2 by linarith)
  have hd : (y-ρ)^2 ≤ 1-ρ^2 := by
    nlinarith [sq_le_sq' (show -√(1-ρ^2) ≤ y-ρ by linarith [sqrt_nonneg (1-ρ^2)])
      (show y-ρ ≤ √(1-ρ^2) by linarith)]
  have he := sq_sqrt (show 0 ≤ 2-y^2 by linarith)
  by_contra ht
  nlinarith [sq_lt_sq' (show -(y-2*ρ) < √(2-y^2) by linarith)
    (show √(2-y^2) < y-2*ρ by linarith)]

/-- A rank exponent at most 3/5 excludes every score strictly above 6/5. -/
theorem budgetTest {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 2*s-1 ≤ phase ρ) (ht : 6/5 < s) :
    3/5 < ρ := by
  have hu := (phaseBound hρ (show (3/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)).1
  have he : √(1+(3/4:ℝ)^2) = 5/4 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [cost, he] at hu
  linarith

#print axioms phaseBound
#print axioms phaseMinimum
#print axioms breakpoint
#print axioms inverseBound
#print axioms budgetTest

end
end SquarePhase
