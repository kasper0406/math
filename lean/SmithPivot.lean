import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SmithPivot
open Matrix
open scoped NNReal
noncomputable section
variable {K I J R : Type*} [Field K] (v : Valuation K ℝ≥0)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]

/-- A diagonal presentation with integral coordinate changes and integral inverses. -/
def Presented (M : Matrix I I K) : Prop :=
  ∃ (A : Matrix I I v.valuationSubring) (d : I → K) (B : Matrix I I v.valuationSubring),
    (∃ L, L * A = 1) ∧ (∃ H, B * H = 1) ∧
      M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype

/-- Row and column permutations may differ. -/
theorem reindex {M : Matrix I I K} (h : Presented v M) (e f : J ≃ I) :
    Presented v (M.submatrix e f) := by
  obtain ⟨A, d, B, ⟨L,hL⟩, ⟨H,hH⟩, rfl⟩ := h
  refine ⟨A.submatrix e e, d ∘ e, B.submatrix e f, ⟨L.submatrix e e, ?_⟩,
    ⟨H.submatrix f e, ?_⟩, ?_⟩
  · rw [submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hH, submatrix_one_equiv]
  · rw [submatrix_mul _ _ e e f e.bijective, submatrix_mul _ _ e e e e.bijective,
      submatrix_diagonal _ _ e.injective, submatrix_map, submatrix_map]

private def lower (x : I → R) (A : Matrix I I R) : Matrix (Option I) (Option I) R :=
  Matrix.of fun i j => match i,j with
  | none, none => 1
  | none, some _ => 0
  | some i, none => x i
  | some i, some j => A i j

private theorem lower_inv (x : I → R) (A L : Matrix I I R) (hL : L * A = 1) :
    ∃ M, M * lower x A = 1 := by
  refine ⟨lower (fun i => -(∑ j, L i j * x j)) L, ?_⟩
  ext i j
  cases i <;> cases j <;> rw [mul_apply, Fintype.sum_option] <;> simp [lower, one_apply]
  rename_i i j
  simpa only [mul_apply,one_apply] using congrArg (fun M => M i j) hL

private theorem upper_inv (x : I → R) (A H : Matrix I I R) (hH : A * H = 1) :
    ∃ M, (lower x Aᵀ)ᵀ * M = 1 := by
  obtain ⟨M,hM⟩ := lower_inv x Aᵀ Hᵀ (by rw [← transpose_mul, hH, transpose_one])
  exact ⟨Mᵀ, by rw [← transpose_mul, hM, transpose_one]⟩

private theorem factor (a b : K) (h : v a ≤ v b) :
    ∃ c : v.valuationSubring, a = (c : K) * b := by
  by_cases hb : b = 0
  · rw [hb, map_zero, nonpos_iff_eq_zero, v.zero_iff] at h
    exact ⟨0, by simp [h]⟩
  have hp := v.pos_iff.mpr hb
  refine ⟨⟨a/b, ?_⟩, (div_mul_cancel₀ _ hb).symm⟩
  rw [v.mem_valuationSubring_iff, v.map_div, div_le_iff₀ hp, one_mul]
  exact h

private theorem leading (M : Matrix (Option I) (Option I) K)
    (hp : ∀ i j, v (M i j) ≤ v (M none none))
    (ih : ∀ N : Matrix I I K, Presented v N) : Presented v M := by
  choose x hx using fun i => factor v _ _ (hp (some i) none)
  choose y hy using fun j => factor v _ _ (hp none (some j))
  let a := M none none
  let N := Matrix.of fun i j => M (some i) (some j) - (x i : K) * a * (y j : K)
  obtain ⟨A, d, B, ⟨L,hL⟩, ⟨H,hH⟩, hN⟩ := ih N
  refine ⟨lower x A, (fun i => Option.elim i a d), (lower y Bᵀ)ᵀ,
    lower_inv x A L hL, upper_inv y B H hH, ?_⟩
  ext i j
  cases i <;> cases j <;> rw [mul_apply, Fintype.sum_option] <;>
    simp [mul_diagonal, lower, Option.elim]
  · rfl
  · rename_i j
    rw [hy, mul_comm]
  · exact hx _
  · rename_i i j
    have hu := congrArg (fun Q => Q i j) hN
    change N i j = _ at hu
    rw [Matrix.mul_apply] at hu
    simp only [N, Matrix.of_apply, mul_diagonal, Matrix.map_apply] at hu
    exact (sub_eq_iff_eq_add'.mp hu)

private theorem step (M : Matrix (Option I) (Option I) K)
    (ih : ∀ N : Matrix I I K, Presented v N) : Presented v M := by
  obtain ⟨⟨a,b⟩, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Option I × Option I))
    (fun z => v (M z.1 z.2)) ⟨(none,none), Finset.mem_univ _⟩
  let e := Equiv.swap none a
  let f := Equiv.swap none b
  have hp : Presented v (M.submatrix e f) := by
    refine leading v _ ?_ ih
    intro i j
    simpa [e,f] using hm (e i, f j) (Finset.mem_univ _)
  have he := reindex v hp e.symm f.symm
  simpa [Matrix.submatrix_submatrix] using he

/-- A square matrix over a real-valued nonarchimedean field has a diagonal
presentation. The factors need not be sorted and may be zero. At each step
a largest entry is moved to the first position and its row and column are
eliminated by integral operations. The valuation need not be discrete. -/
theorem exists_diagonal (M : Matrix I I K) :
    ∃ (A : Matrix I I v.valuationSubring) (d : I → K) (B : Matrix I I v.valuationSubring),
      (∃ L, L * A = 1) ∧ (∃ H, B * H = 1) ∧
        M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype := by
  suffices hh : ∀ (T : Type _) [Fintype T] [DecidableEq T] (N : Matrix T T K), Presented v N from
    hh I M
  intro T hT
  refine Fintype.induction_empty_option (P := fun T _ => ∀ [DecidableEq T]
    (N : Matrix T T K), Presented v N) ?_ ?_ ?_ T
  · intro U W _ e hU _ N
    classical
    let _ := Fintype.ofEquiv _ e.symm
    have hu := reindex v (hU (N.submatrix e e)) e.symm e.symm
    simpa [Matrix.submatrix_submatrix] using hu
  · intro _ N
    exact ⟨1, fun _ => 0, 1, ⟨1, one_mul _⟩, ⟨1, one_mul _⟩, Subsingleton.elim _ _⟩
  · intro U _ hU inst N
    classical
    have hi : inst = (fun a b => Option.instDecidableEq a b) := Subsingleton.elim _ _
    subst inst
    exact step v N hU

#print axioms reindex
#print axioms exists_diagonal
end
end SmithPivot
