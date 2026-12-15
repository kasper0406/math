import WaveWords
namespace OrderedBuckets.Waves
open Finset
open scoped Classical
noncomputable section

/-- All delay groups encode the same word. Early stopping can pick any
group. A late stop pays b per input, enough to encode that word. -/
inductive Stop (s k b : ℕ) : ℕ → ℕ → ℕ → Prop
  | early (first : Fin s → ℕ) (A : Finset (Word s k)) (ok : ∀ w ∈ A, Records first w) :
      Stop s k b A.card 0 0
  | late (A : Finset (Word s k)) : Stop s k b A.card 0 A.card
  | node {x y z a c d l m t} :
      Stop s k b x a l → Stop s k b y c m → Stop s k b z d t →
      Stop s k b (x+y+z) (a+c+d+(x+y+z)) (l+m+t)

variable {s k b n c l : ℕ}

theorem charge (cap : k^s ≤ 2^b) (h : Stop s k b n c l) : Runs 0 n c (l*b) := by
  induction h with
  | early first A ok =>
    simpa using (Runs.leaf (r:=0) A.card 0 (by simpa using one ok))
  | late A =>
    have h : A.card ≤ k^s := by
      simpa [Word,Fintype.card_fun] using A.card_le_univ
    exact .leaf A.card b (by simpa using h.trans cap)
  | node _ _ _ a d e =>
    rw [add_mul,add_mul]
    exact .branch a d e

theorem adaptive {t : ℕ} (cap : k^s ≤ 2^b) (h : Stop s k b (k^s) c l)
    (comparisons : c ≤ t) (scans : l*b ≤ t) :
    (k:ℝ)^s * (s * Real.log k) ≤ (t:ℝ)*(Real.log 3 + Real.log 2) := by
  have hc : (c:ℝ) ≤ t := by exact_mod_cast comparisons
  have hs : (↑(l*b : ℕ):ℝ) ≤ t := by exact_mod_cast scans
  have bound := accounting (charge cap h)
  rw [mul_add]
  simpa [Real.log_pow] using bound.trans (add_le_add
    (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num)))
    (mul_le_mul_of_nonneg_right (by simpa using hs : (↑(l*b : ℕ):ℝ) + ↑(k^s : ℕ)*↑(0:ℕ) ≤ t)
      (Real.log_nonneg (by norm_num))))

#print axioms charge
#print axioms adaptive
end
end OrderedBuckets.Waves
