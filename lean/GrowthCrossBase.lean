import GrowthCrossCurve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Six unchanged Strassen terms. The four-point interpolation
test below will use their private off-diagonal coordinates. -/
namespace GrowthCross.Example
open GrowthExact GrowthTurn Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev I := Fin 4 ⊕ Fin 6

def old : Fin 6 → M :=
  ![!![0,0;1,1],!![1,0;0,0],!![0,0;0,1],!![1,1;0,0],!![-1,0;1,0],!![0,1;0,-1]]

def rotate : Fin 6 → Fin 6 := ![1,5,4,2,3,0]
def next (i : Fin 6) := old (rotate i)
def last (i : Fin 6) := old (rotate (rotate i))

theorem rotate_inj : Function.Injective rotate := by
  have he (i) : rotate (rotate (rotate i)) = i := by fin_cases i <;> rfl
  intro i j h
  rw [← he i,← he j,h]

set_option maxHeartbeats 4000000 in
theorem strassen :
    term (1 : M) 1 1 + ∑ j, term (old j) (next j) (last j) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [Matrix.add_apply,Matrix.sum_apply,term_apply,Matrix.one_apply,
    Prod.mk.injEq,Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
    fin_cases n <;> norm_num [old,next,last,rotate]

theorem old_trace (i : Fin 6) : (next i * last i * old i).trace = 1 := by
  fin_cases i <;> norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,
    next,last,old,rotate]

theorem old_norm (i : Fin 6) : ‖old i‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [GrowthAlignment.rowSquare]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,old]

theorem old_cap (i : Fin 6) : growth (old i) (next i) (last i) ≤ 8 := by
  rw [growth,next,last]
  apply le_trans (mul_le_mul (mul_le_mul (old_norm i) (old_norm _) (norm_nonneg _)
    (by norm_num)) (old_norm _) (norm_nonneg _) (by norm_num))
  norm_num

def Simple {τ : Type*} (A : τ → M) : Prop :=
  ∀ i j (c : ℝ), c ≠ 0 → A i = c • A j → i = j

set_option maxHeartbeats 1500000 in
theorem old_simple : Simple old := by
  intro i j c hc he
  have hw (r s : Fin 2) : old i r s = c * old j r s := by
    rw [he,Matrix.smul_apply,smul_eq_mul]
  have h₀ := hw 0 0
  have h₁ := hw 0 1
  have h₂ := hw 1 0
  have h₃ := hw 1 1
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [old,hc] at h₀ <;> norm_num [old,hc] at h₁ <;>
    norm_num [old,hc] at h₂ <;> norm_num [old,hc] at h₃
  all_goals linarith

theorem old_zero (i : Fin 6) : old i 0 0 * old i 1 1 = 0 := by
  fin_cases i <;> norm_num [old]

/-- Every old triple has a coordinate equal to one, off the space of
triple products of diagonal matrices, where all other old triples vanish. -/
abbrev J := Fin 2 × Fin 2 × Fin 2

def row : Fin 6 → J :=
  ![(1,0,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1),(0,1,0)]
def col : Fin 6 → J :=
  ![(1,0,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1),(0,1,0)]

set_option maxHeartbeats 1500000 in
theorem private_old (i j : Fin 6) :
    term (old j) (next j) (last j) (row i) (col i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [old,next,last,rotate,row,col,term_apply]

def D (x : ℝ) : M := diagonal ![x,1]

theorem D_mul (x y : ℝ) : D x * D y = D (x*y) := by
  rw [D,D,D,diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem D_trace (x : ℝ) : (D x).trace = x+1 := by simp [D,Fin.sum_univ_succ]

theorem private_D (i : Fin 6) (a x y z : ℝ) :
    term (a • D x) (D y) (D z) (row i) (col i) = 0 := by
  fin_cases i <;> simp [term_apply,row,col,D]

theorem D_norm (x : ℝ) (hx : |x| ≤ 20) : ‖D x‖ ≤ 21 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [GrowthAlignment.rowSquare]
  simp [D, Fin.sum_univ_succ]
  nlinarith [sq_abs x,abs_nonneg x]

def L (c t : ℝ) := 1 - c*t

theorem D_simple {τ : Type*} (w t : τ → ℝ) (hw : ∀ i, w i ≠ 0)
    (ht : Function.Injective t) (h0 : ∀ i, t i ≠ 0)
    (u : Fin 6 → Fin 6) (hu : Function.Injective u) :
    Simple (Sum.elim (fun i => w i • D (t i)) (fun j => old (u j))) := by
  rintro (i|i) (j|j) c hc he
  all_goals
    have h₀ := congrArg (fun U : M => U 0 0) he
    have h₁ := congrArg (fun U : M => U 1 1) he
    simp [D] at h₀ h₁
  · have eq := mul_left_cancel₀ (hw i) (h₀.trans (by rw [h₁,mul_assoc]))
    rw [ht eq]
  · have hz := old_zero (u j)
    rcases mul_eq_zero.mp hz with h|h
    · simp [h,hw,h0] at h₀
    · simp [h,hw] at h₁
  · have hz := old_zero (u i)
    rcases mul_eq_zero.mp hz with h|h
    · simp [h,hw,h0,hc] at h₀
    · simp [h,hw,hc] at h₁
  · exact congrArg Sum.inr (hu (old_simple _ _ c hc he))

#print axioms strassen
#print axioms D_simple
end
end GrowthCross.Example
