import GrowthPackingSharedDense

/-! Low Taylor coefficients of a product of real linear factors.
Multiplication by its reflection rules out cancellation at even orders. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {S A : Finset ℝ} {i k : ℝ} {w h d r : ℕ}

def poly (a : ℝ → ℝ) (S : Finset ℝ) : ℝ[X] := ∏ x ∈ S, (1 + C (a x) * X)

def energy (a : ℝ → ℝ) (S : Finset ℝ) (r : ℕ) :=
  (-1:ℝ)^r * (poly a S * poly (-a) S).coeff (2*r)

theorem mirror (a : ℝ → ℝ) (S : Finset ℝ) (r : ℕ) :
    (poly (-a) S).coeff r = (-1:ℝ)^r * (poly a S).coeff r := by
  induction S using Finset.induction_on generalizing r with
  | empty => cases r <;> simp [poly,coeff_one]
  | @insert j S hj ih =>
    have hh (f : ℝ → ℝ) : poly f (insert j S) = poly f S + C (f j) * (poly f S * X) := by
      rw [poly,prod_insert hj]
      unfold poly
      ring
    rw [hh,hh]
    cases r with
    | zero => simp [ih]
    | succ r =>
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X,coeff_mul_X,
        ih,ih,Pi.neg_apply,pow_succ]
      ring

theorem base (a : ℝ → ℝ) (S : Finset ℝ) : energy a S 0 = 1 := by
  simp [energy,poly,coeff_zero_eq_eval_zero,eval_prod]

theorem step (a : ℝ → ℝ) {j : ℝ} (hj : j ∉ S) (r : ℕ) :
    energy a (insert j S) (r+1) = energy a S (r+1) + (a j)^2 * energy a S r := by
  have he : poly a (insert j S) * poly (-a) (insert j S) = poly a S * poly (-a) S -
      C ((a j)^2) * ((poly a S * poly (-a) S) * X^2) := by
    unfold poly
    rw [prod_insert hj,prod_insert hj,Pi.neg_apply,map_neg,map_pow]
    ring
  unfold energy
  rw [he,coeff_sub,coeff_C_mul,show 2*(r+1)=2*r+2 by omega,coeff_mul_X_pow,pow_succ]
  ring

theorem nonneg (a : ℝ → ℝ) (S : Finset ℝ) (r : ℕ) : 0 ≤ energy a S r := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [base]
    | succ r => simp [energy,poly,coeff_one]
  | @insert j S hj ih =>
    cases r with
    | zero => simp [base]
    | succ r =>
      rw [step a hj]
      exact add_nonneg (ih _) (mul_nonneg (sq_nonneg _) (ih _))

theorem lower (a : ℝ → ℝ) (hs : A ⊆ S) (ha : ∀ j ∈ A, 1 ≤ (a j)^2) (r : ℕ) :
    (A.card.choose r:ℝ) ≤ energy a S r := by
  induction S using Finset.induction_on generalizing r A with
  | empty =>
    have : A = ∅ := by simpa using hs
    subst A
    cases r with
    | zero => simp [base]
    | succ r => simpa using nonneg a ∅ (r+1)
  | @insert j S hj ih =>
    cases r with
    | zero => simp [base]
    | succ r =>
      rw [step a hj]
      by_cases h : j ∈ A
      · have hb : A.erase j ⊆ S := by
          intro l hl
          exact (mem_insert.mp (hs (mem_erase.mp hl).2)).resolve_left (mem_erase.mp hl).1
        have hc := ih hb (fun l hl => ha l (mem_erase.mp hl).2)
        rw [show A.card = (A.erase j).card.succ by
          rw [card_erase_of_mem h]; have := card_pos.mpr (show A.Nonempty from ⟨j,h⟩); omega,
          Nat.choose_succ_succ,Nat.cast_add,add_comm]
        exact add_le_add (hc _) ((hc _).trans (le_mul_of_one_le_left (nonneg a _ _) (ha j h)))
      have hb : A ⊆ S := by
        intro l hl
        exact (mem_insert.mp (hs hl)).resolve_left (fun e => h (e ▸ hl))
      exact (ih hb ha _).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (nonneg a _ _)))

#print axioms mirror
#print axioms step
#print axioms lower
end
end GrowthGrid
