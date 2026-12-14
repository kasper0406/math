import SmithResidue
import SmithOrder

/-! A strict upper set of Gibbs weights selects a maximal principal
minor, simultaneously at both ends of a diagonal bond. -/
namespace SmithGauge
open Matrix IsLocalRing Finset SmithMixed SmithCompound Set.powersetCard
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {n k : ℕ}

theorem upper_minor (p : Price.Law (Fin n)) (s : Set.powersetCard (Fin n) k)
    (hs : ∀ i ∈ s.val, ∀ j ∉ s.val, p.w j < p.w i)
    (U : Gauge v.valuationSubring n) (hu : Adapted p (red v U).val) :
    v (compound k (iso v U).inv s s) = 1 := by
  let f := ofFinEmbEquiv.symm s
  let R := red v U
  have he : R.val.submatrix f f * R.inv.submatrix f f = 1 := by
    ext i j
    have hh := congrArg (fun M => M (f i) (f j)) R.val_inv
    simp only [Matrix.mul_apply,Matrix.one_apply,f.injective.eq_iff] at hh
    rw [Matrix.mul_apply,Matrix.one_apply,← hh]
    apply Fintype.sum_of_injective f f.injective
    · intro l hl
      have hi : f i ∈ s.val := (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i,rfl⟩
      have hj := (mem_range_ofFinEmbEquiv_symm_iff_mem s l).not.mp hl
      have hz : R.val (f i) l = 0 := by
        by_contra hn
        exact (hs _ hi _ hj).not_ge (hu.2 _ _ hn)
      rw [hz,zero_mul]
    · intro l
      rfl
  change v (compound k (U.inv.map v.valuationSubring.subtype) s s) = 1
  rw [compound_map,Matrix.map_apply]
  apply (SmithReduction.residue_ne_zero_iff v (compound k U.inv s s)).mp
  change ((compound k U.inv).map (residue v.valuationSubring)) s s ≠ 0
  rw [← compound_map]
  exact det_ne_zero_of_left_inverse he

private theorem abs_compound (A : Matrix (Fin n) (Fin n) v.valuationSubring)
    (s t : Set.powersetCard (Fin n) k) :
    v (compound k (A.map v.valuationSubring.subtype) s t) ≤ 1 := by
  rw [compound_map]
  exact (compound k A s t).property

theorem maximal_pair (d : Fin n → K) (hd : ∀ i, d i ≠ 0)
    (p : Price.Law (Fin n)) (s : Set.powersetCard (Fin n) k)
    (hs : ∀ i ∈ s.val, ∀ j ∉ s.val, p.w j < p.w i)
    (hg : ∀ i ∈ s.val, ∀ j ∉ s.val, v (d j) < v (d i))
    (U V : Gauge v.valuationSubring n) (hu : Adapted p (red v U).val)
    (hv : Adapted p (red v V).val) :
    v (compound k (pair (diagonal d) (iso v U) (iso v V)) s s) = v (∏ i ∈ s.val, d i) := by
  classical
  have he : compound k (iso v U).invᵀ s s = compound k (iso v U).inv s s := by
    simp only [compound, Matrix.of_apply, ← transpose_submatrix, det_transpose]
  rw [pair,compound_smith,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ s)]
  have heq : v ((compound k (iso v U).invᵀ *
      diagonal (fun t : Set.powersetCard (Fin n) k => ∏ i ∈ t.val, d i)) s s *
      compound k (iso v V).inv s s) = v (∏ i ∈ s.val, d i) := by
    rw [mul_diagonal,he,map_mul,map_mul,upper_minor v p s hs U hu,upper_minor v p s hs V hv,
      one_mul,mul_one]
  refine Eq.trans (v.map_add_eq_of_lt_left ?_) heq
  rw [heq]
  apply v.map_sum_lt (SmithReduction.prodPos v d hd s.val).ne'
  intro t ht
  have hn : t.val ≠ s.val := fun h => (mem_erase.mp ht).1 (Subtype.ext h)
  have hc : t.val.card = s.val.card :=
    (show t.val.card = k from t.property).trans (Eq.symm s.property)
  have hlt : v (∏ i ∈ t.val, d i) < v (∏ i ∈ s.val, d i) := by
    rw [← NNReal.coe_lt_coe,map_prod,map_prod,NNReal.coe_prod,NNReal.coe_prod]
    exact SmithGap.strictTopProduct (fun i => (v (d i) : ℝ))
      (fun i => NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))) s.val t.val
      (fun i hi j hj => NNReal.coe_lt_coe.mpr (hg i hi j hj)) hc hn
  have h1 : v (compound k (iso v U).invᵀ s t) ≤ 1 := by
    change v (compound k (U.inv.map v.valuationSubring.subtype)ᵀ s t) ≤ 1
    rw [← transpose_map]
    exact abs_compound v _ _ _
  have h2 : v (compound k (iso v V).inv t s) ≤ 1 := abs_compound v V.inv t s
  rw [mul_diagonal,map_mul,map_mul]
  exact lt_of_le_of_lt ((mul_le_of_le_one_right zero_le h2).trans
    (mul_le_of_le_one_left zero_le h1)) hlt

end
end SmithGauge
