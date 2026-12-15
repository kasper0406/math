import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Complexity accounting for an abstract ternary tree. Arguments are
input count, total comparisons and total mandatory attempts.
The reduction to leaves of bounded capacity is an external hypothesis. -/
namespace OrderedBuckets

inductive Runs (r : ℕ) : ℕ → ℕ → ℕ → Prop where
  | leaf (n a : ℕ) (cap : n ≤ 2 ^ (a+r)) : Runs r n 0 (n*a)
  | branch {x y z cx cy cz ax ay az}
      (l : Runs r x cx ax) (m : Runs r y cy ay) (u : Runs r z cz az) :
      Runs r (x+y+z) (cx+cy+cz+(x+y+z)) (ax+ay+az)

theorem part (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) :
    x*Real.log s ≤ x*Real.log x + x*Real.log 3 + s/3 - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; linarith
  have he := Real.log_le_sub_one_of_pos (show 0 < s/(3*x) by positivity)
  rw [Real.log_div hs.ne' (by positivity),Real.log_mul (by norm_num) h.ne'] at he
  have hh := mul_le_mul_of_nonneg_right he h.le
  rw [sub_mul,sub_mul,one_mul,show s/(3*x)*x=s/3 by field_simp] at hh
  linarith only [hh]

theorem split3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)*Real.log (x+y+z) ≤ x*Real.log x + y*Real.log y + z*Real.log z +
    (x+y+z)*Real.log 3 := by
  rcases (show 0 ≤ x+y+z by positivity).eq_or_lt with h|h
  · have h1 : x=0 := by linarith
    have h2 : y=0 := by linarith
    have h3 : z=0 := by linarith
    simp [h1,h2,h3]
  linarith only [part _ _ hx h,part _ _ hy h,part _ _ hz h]

theorem accounting {r n c a : ℕ} (runs : Runs r n c a) :
    (n:ℝ)*Real.log n ≤ (c:ℝ)*Real.log 3 + ((a:ℝ)+(n:ℝ)*r)*Real.log 2 := by
  induction runs with
  | leaf n a cap =>
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    have hc : (n:ℝ) ≤ (2:ℝ) ^ (a+r) := by exact_mod_cast cap
    have hh := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at hh
    push_cast at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]
  | @branch x y z cx cy cz ax ay az _ _ _ hl hm hu =>
    push_cast
    linarith only [hl,hm,hu,split3 _ _ _ (Nat.cast_nonneg x) (Nat.cast_nonneg y)
      (Nat.cast_nonneg z)]

#print axioms part
#print axioms split3
#print axioms accounting
end OrderedBuckets
