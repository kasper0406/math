import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact optimization of the four-letter bound for coherent routing. -/
namespace Routing
noncomputable section
open Real

def ent (x : ℝ) := x * (-log x)
def binary (x : ℝ) := ent x + ent (1-x)
def score (q a b c t : ℝ) :=
  binary a + binary c + (ent (a+t) + ent b + ent c) + (1-t) * log q

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ent x ≤ x * (-log y) + y - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp [ent, hy.le]
  have hl := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl h.le
  simp only [sub_mul, div_mul_cancel₀ _ h.ne'] at hh
  unfold ent
  linarith

def u := (Real.sqrt 5 - 1) / 2

lemma facts : 0 < u ∧ u < 1 ∧ u^2 + u = 1 ∧ 2*u^2 + u^3 = 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  have hu : u^2 + u = 1 := by unfold u; nlinarith
  refine ⟨?_, ?_, hu, ?_⟩
  · unfold u; nlinarith
  · unfold u; nlinarith
  · nlinarith [congrArg (fun z : ℝ => z*u) hu]

lemma binary_bound {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) :
    binary x ≤ -(1+x)*log u := by
  obtain ⟨hp,_,he,_⟩ := facts
  have h := tangent hx (pow_pos hp 2)
  rw [log_pow] at h
  norm_num at h
  unfold binary
  linarith [tangent (sub_nonneg.mpr hl) hp]

def phi := (1 + Real.sqrt 5) / 2

lemma log_phi : log phi = -log u := by
  have h : phi * u = 1 := by
    unfold phi u
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  rw [show phi = u⁻¹ from eq_inv_of_mul_eq_one_left h, log_inv]

/-- Every admissible type is bounded, including boundary types with zeros. -/
theorem upper {q a b c t : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hs : a+b+c+t = 1) :
    score q a b c t ≤ log q + 5 * log phi := by
  obtain ⟨hp,hl,_,he⟩ := facts
  have h1 := tangent (add_nonneg ha ht) (pow_pos hp 2)
  have h2 := tangent hb (pow_pos hp 3)
  have h3 := tangent hc (pow_pos hp 2)
  rw [log_pow] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold score
  rw [log_phi]
  linarith [binary_bound ha (by linarith), binary_bound hc (by linarith),
    congrArg (fun z : ℝ => z * log u) hs, mul_nonneg ht (log_nonneg hq),
    mul_nonpos_of_nonneg_of_nonpos ht (log_neg hp hl).le]

theorem attained (q : ℝ) :
    score q (u^2) (u^3) (u^2) 0 = log q + 5 * log phi := by
  obtain ⟨_,_,he,hb⟩ := facts
  unfold score binary ent
  rw [add_zero, show 1 - u^2 = u by linarith, log_pow, log_pow, log_phi]
  norm_num
  linarith [congrArg (fun z : ℝ => z * log u) he, congrArg (fun z : ℝ => z * log u) hb]

#print axioms upper
#print axioms attained
end
end Routing
