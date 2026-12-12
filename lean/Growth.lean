import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bounds from the required coefficients of a real bilinear algorithm.
B is indexed by (k,j) and C by (i,k). Off-support cancellations are not required. -/

namespace Growth
open Finset
noncomputable section

variable {n r : ℕ}
abbrev Block (n : ℕ) := Fin n → Fin n → ℝ
def ss (a : Block n) := ∑ i, ∑ j, (a i j)^2
def mass (a : Block n) := ∑ i, ∑ j, |a i j|
def tri (a b c : Block n) :=
  ∑ p : Fin n × Fin n, (∑ j, a p.1 j * b p.2 j) * c p.1 p.2

theorem tri_sq (a b c : Block n) :
    tri a b c ^ 2 ≤ ss a * ss b * ss c := by
  unfold tri
  apply (sum_mul_sq_le_sq_mul_sq univ
    (fun p : Fin n × Fin n => ∑ j, a p.1 j * b p.2 j) (fun p => c p.1 p.2)).trans
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  unfold ss
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ => sum_mul_sq_le_sq_mul_sq univ (a i) (b k)

def Covers (a b c : Fin r → Block n) : Prop :=
  ∀ i j k, 1 ≤ ∑ t, a t i j * b t k j * c t i k

theorem trace_bound (a b c : Fin r → Block n) (h : Covers a b c) :
    (n : ℝ)^3 ≤ ∑ t, tri (a t) (b t) (c t) := by
  unfold tri
  rw [sum_comm]
  calc
    _ = ∑ _p : Fin n × Fin n, ∑ _j : Fin n, (1 : ℝ) := by
      simp [Fintype.card_prod]; ring
    _ ≤ _ := by
      refine sum_le_sum fun p _ => ?_
      simp only [sum_mul]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun (t : Fin r) (j : Fin n) => a t p.1 j * b t p.2 j * c t p.1 p.2)]
      exact sum_le_sum fun j _ => h p.1 j p.2

theorem gamma (a b c : Fin r → Block n) (h : Covers a b c) :
    (n : ℝ)^3 ≤ ∑ t, Real.sqrt (ss (a t) * ss (b t) * ss (c t)) :=
  (trace_bound a b c h).trans (sum_le_sum fun t _ =>
    Real.le_sqrt_of_sq_le (tri_sq (a t) (b t) (c t)))

theorem quadratic (a b c : Fin r → Block n) (h : Covers a b c) :
    (n : ℝ)^6 ≤ (r : ℝ) * ∑ t, ss (a t) * ss (b t) * ss (c t) := by
  have H := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1 : ℝ))
    (fun t => tri (a t) (b t) (c t))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at H
  calc
    _ = ((n : ℝ)^3)^2 := by ring
    _ ≤ (∑ t, tri (a t) (b t) (c t))^2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (pow_nonneg (Nat.cast_nonneg _) _) (trace_bound a b c h)
    _ ≤ _ := H.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun t _ => tri_sq (a t) (b t) (c t)) (Nat.cast_nonneg _))

def root (a : Block n) : Block n := fun i j => Real.sqrt |a i j|

theorem root_ss (a : Block n) : ss (root a) = mass a := by
  simp [ss,root,mass,Real.sq_sqrt]

theorem root_cover (a b c : Fin r → Block n) (h : Covers a b c) :
    Covers (fun t => root (a t)) (fun t => root (b t)) (fun t => root (c t)) := by
  intro i j k
  let f := fun t => root (a t) i j * root (b t) k j * root (c t) i k
  have hf : ∀ t, 0 ≤ f t := fun _ =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have low : 1 ≤ ∑ t, (f t)^2 := by
    refine (h i j k).trans (sum_le_sum fun t _ => ?_)
    simp only [f, root, mul_pow, Real.sq_sqrt (abs_nonneg _), ← abs_mul]
    exact le_abs_self _
  have high : (∑ t, (f t)^2) ≤ (∑ t, f t)^2 := by
    rw [sq (∑ t, f t), sum_mul]
    refine sum_le_sum fun t _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun q _ => hf q) (mem_univ t)) (hf t)
  change 1 ≤ ∑ t, f t
  nlinarith only [low, high, sum_nonneg (s := univ) (fun t _ => hf t)]

theorem entrywise (a b c : Fin r → Block n) (h : Covers a b c) :
    (n : ℝ)^6 ≤ (r : ℝ) * ∑ t, mass (a t) * mass (b t) * mass (c t) := by
  simpa only [root_ss] using quadratic _ _ _ (root_cover a b c h)

#print axioms gamma
#print axioms quadratic
#print axioms entrywise
end
end Growth
