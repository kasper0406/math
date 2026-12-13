import SmithReductionSort
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Intrinsic Smith power sums and their behavior on independent products. -/
namespace SmithReductionSpectrum
open Matrix
open scoped NNReal Kronecker
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (v : Valuation K ℝ≥0)

/-- A diagonal presentation with no ordering or rank requirement. -/
def Presents (M : Matrix I I K) (d : I → K) : Prop :=
  ∃ (A B : Matrix I I v.valuationSubring), (∃ L, L * A = 1) ∧ (∃ H, B * H = 1) ∧
    M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype

theorem exists_presentation (M : Matrix I I K) : ∃ d, Presents v M d := by
  obtain ⟨A,d,B,h⟩ := SmithPivot.exists_diagonal v M
  exact ⟨d,A,B,h⟩

/-- Order only the internal coordinates. The outer relabelling is fixed,
so two presentations can be compared on the identical matrix. -/
theorem sorted {n : ℕ} (u : Fin n ≃ I) (M : Matrix I I K)
    (d : I → K) (h : Presents v M d) :
    ∃ e : Fin n ≃ I, Antitone (fun i => v (d (e i))) ∧
      Presents v (M.submatrix u u) (d ∘ e) := by
  let f := fun i => OrderDual.toDual (v (d (u i)))
  let e := (Tuple.sort f).trans u
  obtain ⟨A,B,⟨L,hL⟩,⟨H,hH⟩,hM⟩ := h
  refine ⟨e, Tuple.monotone_sort f, A.submatrix u e, B.submatrix e u,
    ⟨L.submatrix e u, ?_⟩, ⟨H.submatrix u e, ?_⟩, ?_⟩
  · rw [submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hH, submatrix_one_equiv]
  · rw [← submatrix_diagonal_equiv]
    change M.submatrix u u = (A.map v.valuationSubring.subtype).submatrix u e *
      (diagonal d).submatrix e e * (B.map v.valuationSubring.subtype).submatrix e u
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hM]

/-- Every diagonal presentation gives the same multiset of absolute values,
expressed by the existence of a matching permutation. -/
theorem invariant (M : Matrix I I K) (d e : I → K)
    (h : Presents v M d) (g : Presents v M e) :
    ∃ σ : Equiv.Perm I, ∀ i, v (d i) = v (e (σ i)) := by
  let u := (Fintype.equivFin I).symm
  obtain ⟨a,hs,A,B,hA,hB,hM⟩ := sorted v u M d h
  obtain ⟨b,ht,C,D,hC,hD,hN⟩ := sorted v u M e g
  have he := SmithReductionSort.unique v (M.submatrix u u) (d ∘ a) (e ∘ b) A B C D
    hs ht hA hB hC hD hM hN
  refine ⟨a.symm.trans b, fun i => ?_⟩
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using he (a.symm i)

/-- The Smith power sum includes the whole diagonal. For p positive,
all zero entries contribute zero. -/
def power (p : ℝ) (M : Matrix I I K) : ℝ :=
  ∑ i, (v ((exists_presentation v M).choose i) : ℝ) ^ p

theorem power_presented (p : ℝ) (M : Matrix I I K) (d : I → K) (h : Presents v M d) :
    power v p M = ∑ i, (v (d i) : ℝ) ^ p := by
  obtain ⟨σ,hσ⟩ := invariant v M _ d (exists_presentation v M).choose_spec h
  unfold power
  simp_rw [hσ]
  exact Equiv.sum_comp σ (fun i => (v (d i) : ℝ) ^ p)

theorem power_eq (p : ℝ) (M : Matrix I I K) (d : I → K)
    (A B : Matrix I I v.valuationSubring) (hA : ∃ L, L * A = 1) (hB : ∃ H, B * H = 1)
    (hM : M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype) :
    power v p M = ∑ i, (v (d i) : ℝ) ^ p :=
  power_presented v p M d ⟨A,B,hA,hB,hM⟩

/-- Tensoring two diagonal presentations multiplies their entries pairwise. -/
theorem tensor (M : Matrix I I K) (N : Matrix J J K) (d : I → K) (e : J → K)
    (h : Presents v M d) (g : Presents v N e) :
    Presents v (M ⊗ₖ N) (fun z => d z.1 * e z.2) := by
  obtain ⟨A,B,⟨L,hL⟩,⟨H,hH⟩,rfl⟩ := h
  obtain ⟨C,D,⟨P,hP⟩,⟨Q,hQ⟩,rfl⟩ := g
  refine ⟨A ⊗ₖ C, B ⊗ₖ D, ⟨L ⊗ₖ P, ?_⟩, ⟨H ⊗ₖ Q, ?_⟩, ?_⟩
  · rw [← mul_kronecker_mul, hL, hP, one_kronecker_one]
  · rw [← mul_kronecker_mul, hH, hQ, one_kronecker_one]
  · rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    rfl

theorem power_kronecker (p : ℝ) (M : Matrix I I K) (N : Matrix J J K) :
    power v p (M ⊗ₖ N) = power v p M * power v p N := by
  obtain ⟨d,h⟩ := exists_presentation v M
  obtain ⟨e,g⟩ := exists_presentation v N
  rw [power_presented v p _ _ (tensor v M N d e h g), power_presented v p _ d h,
    power_presented v p _ e g, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [map_mul, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    Finset.mul_sum]

#print axioms invariant
#print axioms power_eq
#print axioms power_kronecker
/-- A direct sum concatenates the two Smith lists, up to permutation. -/
theorem blocks (M : Matrix I I K) (N : Matrix J J K) (d : I → K) (e : J → K)
    (h : Presents v M d) (g : Presents v N e) :
    Presents v (fromBlocks M 0 0 N) (Sum.elim d e) := by
  obtain ⟨A,B,⟨L,hL⟩,⟨H,hH⟩,rfl⟩ := h
  obtain ⟨C,D,⟨P,hP⟩,⟨Q,hQ⟩,rfl⟩ := g
  refine ⟨fromBlocks A 0 0 C, fromBlocks B 0 0 D, ⟨fromBlocks L 0 0 P, ?_⟩,
    ⟨fromBlocks H 0 0 Q, ?_⟩, ?_⟩
  · simp [fromBlocks_multiply,hL,hP,fromBlocks_one]
  · simp [fromBlocks_multiply,hH,hQ,fromBlocks_one]
  · rw [← fromBlocks_diagonal]
    simp [fromBlocks_map,fromBlocks_multiply,-fromBlocks_diagonal]

theorem power_directSum (p : ℝ) (M : Matrix I I K) (N : Matrix J J K) :
    power v p (fromBlocks M 0 0 N) = power v p M + power v p N := by
  obtain ⟨d,h⟩ := exists_presentation v M
  obtain ⟨e,g⟩ := exists_presentation v N
  rw [power_presented v p _ _ (blocks v M N d e h g), power_presented v p _ d h,
    power_presented v p _ e g, Fintype.sum_sum_type]
  rfl

/-- Only positive powers are used for Smith prices. Zero factors then
contribute nothing, and nonzero matrices are exactly those with positive power sum. -/
theorem power_pos_iff (p : ℝ) (hp : 0 < p) (M : Matrix I I K) :
    0 < power v p M ↔ M ≠ 0 := by
  constructor
  · rintro h rfl
    have hz : Presents v (0 : Matrix I I K) 0 :=
      ⟨1,1,⟨1,Matrix.one_mul _⟩,⟨1,Matrix.one_mul _⟩,by simp⟩
    rw [power_presented v p 0 0 hz] at h
    simp [Real.zero_rpow hp.ne'] at h
  · intro hm
    obtain ⟨d,h⟩ := exists_presentation v M
    rw [power_presented v p _ _ h]
    have hn : ∃ i, d i ≠ 0 := by
      by_contra! hzero
      obtain ⟨A,B,_,_,he⟩ := h
      exact hm (by rw [he, show d = 0 from funext hzero]; simp)
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      ⟨i, Finset.mem_univ _, Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr hi)) _⟩

#print axioms power_directSum
#print axioms power_pos_iff

end
end SmithReductionSpectrum
