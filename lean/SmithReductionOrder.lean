import SmithAdelicDiagonal

/-! Initial minors in any two orders give lower bounds for the
logarithmic Smith prefixes. Row and column orders may differ. -/
namespace SmithGauge.Reduction
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n k : ℕ}

open Set.powersetCard

def subset (p : Fin k ↪ Fin n) : Set.powersetCard (Fin n) k :=
  ⟨univ.map p, by change (univ.map p).card = k; simp⟩

theorem reorder (p : Fin k ↪ Fin n) :
    ∃ e : Equiv.Perm (Fin k), ∀ i, ofFinEmbEquiv.symm (subset p) (e i) = p i := by
  let f := ofFinEmbEquiv.symm (subset p)
  have he (i : Fin k) : ∃ j, f j = p i :=
    (mem_range_ofFinEmbEquiv_symm_iff_mem (subset p) _).mpr
      (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  choose e h using he
  have hi : Function.Injective e :=
    fun i j hij => p.injective ((h i).symm.trans ((congrArg f hij).trans (h j)))
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi),h⟩

theorem minor_ne (M : Matrix (Fin n) (Fin n) L) (p q : Fin k ↪ Fin n)
    (h : (M.submatrix p q).det ≠ 0) : compound k M (subset p) (subset q) ≠ 0 := by
  obtain ⟨e,he⟩ := reorder p
  obtain ⟨f,hf⟩ := reorder q
  let N := M.submatrix (ofFinEmbEquiv.symm (subset p)) (ofFinEmbEquiv.symm (subset q))
  have hh : M.submatrix p q = (N.submatrix e id).submatrix id f := by
    ext i j : 1
    simp only [N, submatrix_apply,id_eq,he,hf]
  change N.det ≠ 0
  intro hn
  apply h
  rw [hh,det_permute',det_permute,hn,mul_zero,mul_zero]

theorem minor_unit (M : Matrix (Fin n) (Fin n) v.valuationSubring) (p q : Fin k ↪ Fin n)
    (h : ((M.map (IsLocalRing.residue _)).submatrix p q).det ≠ 0) :
    v (compound k (M.map v.valuationSubring.subtype) (subset p) (subset q)) = 1 := by
  have he := minor_ne _ p q h
  rw [compound_map,Matrix.map_apply,SmithReduction.residue_ne_zero_iff] at he
  rw [compound_map,Matrix.map_apply]
  exact he

#print axioms minor_unit

end
end SmithGauge.Reduction
