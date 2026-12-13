import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exterior powers and the matrix of all minors of a fixed size. -/
namespace SmithCompound
open Set Set.powersetCard Matrix
noncomputable section

variable {R S I J K : Type*} [CommRing R] [CommRing S]
    [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Row and column subsets use their increasing enumerations. -/
def compound (k : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I k) (powersetCard J k) R :=
  Matrix.of fun s t => (A.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det

section finite
variable [Fintype I] [Fintype J] [Fintype K]

theorem compound_eq (k : ℕ) (A : Matrix I J R) :
    compound k A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower k)
      ((Pi.basisFun R I).exteriorPower k) (exteriorPower.map k A.toLin') := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  unfold compound
  rw [Matrix.of_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply]

theorem compound_mul (k : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound k (A * B) = compound k A * compound k B := by
  rw [compound_eq, compound_eq, compound_eq, Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower k)]

end finite

/-- No factorial occurs. In Smith coordinates the exterior power is diagonal,
with entries indexed by products of k distinct factors. -/
theorem compound_diagonal (k : ℕ) (d : I → R) :
    compound k (Matrix.diagonal d) =
      Matrix.diagonal (fun s : powersetCard I k => ∏ i ∈ s.val, d i) := by
  ext s t
  rw [compound, Matrix.of_apply]
  by_cases h : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq, Matrix.submatrix_diagonal _ _ (ofFinEmbEquiv.symm s).injective,
      Matrix.det_diagonal]
    apply Finset.prod_bij (fun i _ => ofFinEmbEquiv.symm s i)
    · intro i _
      exact (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
    · exact fun _ _ _ _ h' => (ofFinEmbEquiv.symm s).injective h'
    · intro i hi
      obtain ⟨j, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨a, ha, ha'⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr ha
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
    intro he
    exact ha' ((mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, he.symm⟩)

/-- Formation of minors commutes with reduction along a ring homomorphism. -/
theorem compound_map (k : ℕ) (f : R →+* S) (A : Matrix I J R) :
    compound k (A.map f) = (compound k A).map f := by
  ext s t
  simp only [compound, Matrix.of_apply, Matrix.map_apply, RingHom.map_det]
  rfl

theorem compound_one (k : ℕ) :
    compound k (1 : Matrix I I R) = 1 := by
  rw [← Matrix.diagonal_one, compound_diagonal]
  simp

section change
variable [Fintype I] [Fintype J] [Fintype K]

/-- Minors of a matrix in a Smith presentation, before any normalization. -/
theorem compound_smith (k : ℕ) (A : Matrix I J R) (d : J → R) (B : Matrix J K R) :
    compound k (A * Matrix.diagonal d * B) =
      compound k A * Matrix.diagonal (fun p : powersetCard J k => ∏ i ∈ p.val, d i) *
        compound k B := by
  rw [compound_mul, compound_mul, compound_diagonal]

/-- A one-sided matrix inverse remains one-sided on the exterior power
after applying a ring homomorphism, in particular on passing to residues. -/
theorem compound_inverse (k : ℕ) (f : R →+* S) (A : Matrix I J R)
    (B : Matrix J I R) (h : A * B = 1) :
    (compound k A).map f * (compound k B).map f = 1 := by
  rw [← Matrix.map_mul, ← compound_mul, h, compound_one, Matrix.map_one _ f.map_zero f.map_one]

variable [Nontrivial S]

/-- There is a nonzero summand in the reduced Cauchy–Binet formula for
each principal minor of the identity. -/
theorem exists_minor_pair (k : ℕ) (f : R →+* S) (A : Matrix I J R)
    (B : Matrix J I R) (h : A * B = 1) (p : powersetCard I k) :
    ∃ t, f (compound k A p t) ≠ 0 ∧ f (compound k B t p) ≠ 0 := by
  have hn : ((compound k A).map f * (compound k B).map f) p p ≠ 0 := by
    rw [compound_inverse k f A B h, Matrix.one_apply_eq]
    exact one_ne_zero
  rw [Matrix.mul_apply] at hn
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩

theorem exists_minor_column (k : ℕ) (f : R →+* S) (A : Matrix I J R)
    (L : Matrix J I R) (h : L * A = 1) (p : powersetCard J k) :
    ∃ s, f (compound k A s p) ≠ 0 := by
  obtain ⟨s, _, hs⟩ := exists_minor_pair k f L A h p
  exact ⟨s, hs⟩

theorem exists_minor_row (k : ℕ) (f : R →+* S) (B : Matrix J I R)
    (H : Matrix I J R) (h : B * H = 1) (p : powersetCard J k) :
    ∃ s, f (compound k B p s) ≠ 0 := by
  obtain ⟨s, hs, _⟩ := exists_minor_pair k f B H h p
  exact ⟨s, hs⟩

variable {α : Type*} [LinearOrder α]

private theorem greatest {T : Type*} [Fintype T] {P : T → Prop} (hp : ∃ t, P t) (a : T → α) :
    ∃ x, IsGreatest {r | ∃ t, P t ∧ a t = r} x := by
  classical
  obtain ⟨t, ht⟩ := hp
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) a
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  refine ⟨a s, ⟨s, (Finset.mem_filter.mp hs).2, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)

theorem isGreatest_column (k : ℕ) (f : R →+* S) (A : Matrix I J R)
    (L : Matrix J I R) (h : L * A = 1) (p : powersetCard J k) (a : powersetCard I k → α) :
    ∃ x, IsGreatest {r | ∃ s, f (compound k A s p) ≠ 0 ∧ a s = r} x :=
  greatest (exists_minor_column k f A L h p) a

theorem isGreatest_row (k : ℕ) (f : R →+* S) (B : Matrix J I R)
    (H : Matrix I J R) (h : B * H = 1) (p : powersetCard J k) (b : powersetCard I k → α) :
    ∃ y, IsGreatest {r | ∃ s, f (compound k B p s) ≠ 0 ∧ b s = r} y :=
  greatest (exists_minor_row k f B H h p) b
end change

#print axioms compound_eq
#print axioms compound_mul
#print axioms compound_diagonal
#print axioms compound_map
#print axioms compound_smith
#print axioms compound_inverse
#print axioms exists_minor_pair
#print axioms isGreatest_column
#print axioms isGreatest_row

end
end SmithCompound
