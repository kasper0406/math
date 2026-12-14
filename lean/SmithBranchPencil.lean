import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Price

/-! A binary matrix pencil always has a singular member over an
algebraically closed field, including in characteristic two. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

abbrev Bit := Fin 2
abbrev Arm := Fin 3
abbrev Label := Arm → Bit
abbrev Mat (K : Type) := Matrix Bit Bit K
variable {K : Type} [Field K]

open Polynomial

theorem lower_row (A : Mat K) (h : A.det = 0) :
    ∃ B : Mat K, B.det ≠ 0 ∧ ∀ j, (B*A) 1 j = 0 := by
  rw [det_fin_two] at h
  by_cases ha : A 0 0 = 0
  · by_cases hb : A 0 1 = 0
    · refine ⟨!![0,1;1,0],by simp [det_fin_two],?_⟩
      intro j
      fin_cases j <;> simp [Matrix.mul_apply,Bit,Fin.sum_univ_succ,ha,hb]
    refine ⟨!![1,0;-(A 1 1),A 0 1],by simpa [det_fin_two] using hb,?_⟩
    intro j
    fin_cases j <;> simp [Matrix.mul_apply,Bit,Fin.sum_univ_succ] <;> first | ring1 | linear_combination -h
  · refine ⟨!![1,0;-(A 1 0),A 0 0],by simpa [det_fin_two] using ha,?_⟩
    intro j
    fin_cases j <;> simp [Matrix.mul_apply,Bit,Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

theorem concentrate (A : Mat K) (h : A.det = 0) :
    ∃ U V : Mat K, U.det ≠ 0 ∧ V.det ≠ 0 ∧
      ∀ i j, (U*A*Vᵀ) i j ≠ 0 → i = 0 ∧ j = 0 := by
  obtain ⟨U,hu,hU⟩ := lower_row A h
  obtain ⟨V,hv,hV⟩ := lower_row Aᵀ (by rwa [det_transpose])
  refine ⟨U,V,hu,hv,?_⟩
  intro i j hn
  constructor
  · fin_cases i
    · rfl
    exact (hn (by rw [Matrix.mul_apply]; exact sum_eq_zero fun k _ => mul_eq_zero_of_left (hU k) _)).elim
  · fin_cases j
    · rfl
    apply (hn _).elim
    rw [Matrix.mul_assoc,show A*Vᵀ = (V*Aᵀ)ᵀ by simp,Matrix.mul_apply]
    exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hV k)

theorem singular [IsAlgClosed K] (A B : Mat K) :
    ∃ G : Mat K, G.det ≠ 0 ∧ (G 0 0 • A + G 0 1 • B).det = 0 := by
  by_cases ha : A.det = 0
  · exact ⟨1,by simp,by simpa using ha⟩
  let c := A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (C A.det * X^2 + C c * X + C B.det)
    (by rw [degree_quadratic ha]; decide)
  refine ⟨!![x,1;1,0],by simp [det_fin_two],?_⟩
  simp only [Polynomial.IsRoot,eval_add,eval_mul,eval_C,eval_pow,eval_X,c,det_fin_two] at hx
  simp [det_fin_two]
  linear_combination hx

#print axioms concentrate
#print axioms singular
end
end SmithMixed.Flag.Joint.Branch
