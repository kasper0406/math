import SmithRect

/-! A generalized inverse over a valued field whose two associated
projections are integral, and compression in arbitrary exterior matrices. -/
namespace SmithIdeal
open Matrix SmithReductionSpectrum Finset
open scoped NNReal
noncomputable section

variable {K I J : Type} [Field K] (v : Valuation K ℝ≥0)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem square_inverse (X : Matrix I I K) :
    ∃ Y : Matrix I I K, X*Y*X = X ∧
      (∀ i j, v ((X*Y) i j) ≤ 1) ∧ (∀ i j, v ((Y*X) i j) ≤ 1) := by
  obtain ⟨d,A,B,⟨L,hl⟩,⟨R,hr⟩,hm⟩ := exists_presentation v X
  let φ := v.valuationSubring.subtype
  have ha : L.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hb : B.map φ * R.map φ = 1 := by
    rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero φ) (map_one φ)]
  let D := diagonal d
  let H := diagonal (fun i => (d i)⁻¹)
  have he : D * H * D = D := by
    unfold D H
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_mul_cancel _
  have hx : ∀ i j, v ((D*H) i j) ≤ 1 := by
    intro i j
    unfold D H
    rw [diagonal_mul_diagonal]
    by_cases h : i = j
    · subst j
      by_cases hz : d i = 0 <;> simp [hz]
    · simp [diagonal_apply_ne _ h]
  have hc : H*D = D*H := by
    unfold D H
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  let Y := R.map φ * H * L.map φ
  have hxy : X*Y = A.map φ * (D*H) * L.map φ := by
    rw [hm]
    unfold D Y
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (B.map φ),hb,Matrix.mul_one]
  have hyx : Y*X = R.map φ * (D*H) * B.map φ := by
    rw [hm,← hc]
    unfold D Y
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (L.map φ),ha,Matrix.mul_one]
  refine ⟨Y,?_,?_,?_⟩
  · rw [hxy,hm]
    change A.map φ * (D*H) * L.map φ * (A.map φ * D * B.map φ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (L.map φ),ha,
      Matrix.mul_one,Matrix.mul_assoc _ (D*H),he]
  · rw [hxy]
    exact SmithMax.entry_bound v A _ L 1 hx
  · rw [hyx]
    exact SmithMax.entry_bound v R _ B 1 hx

/-- Neither the matrix nor its generalized inverse needs integral entries. -/
theorem split_inverse (X : Matrix I J K) :
    ∃ Y : Matrix J I K, X*Y*X = X ∧
      (∀ i j, v ((X*Y) i j) ≤ 1) ∧ (∀ i j, v ((Y*X) i j) ≤ 1) := by
  obtain ⟨Z,hz,hl,hr⟩ := square_inverse v (pad X)
  let Y := Z.submatrix Sum.inr Sum.inl
  have he (i j : I) : (X*Y) i j = (pad X*Z) (.inl i) (.inl j) := by
    simp [pad,Y,Matrix.mul_apply,Fintype.sum_sum_type]
  have hf (i j : J) : (Y*X) i j = (Z*pad X) (.inr i) (.inr j) := by
    simp [pad,Y,Matrix.mul_apply,Fintype.sum_sum_type]
  refine ⟨Y,?_,fun i j => (he i j) ▸ hl _ _,fun i j => (hf i j) ▸ hr _ _⟩
  ext i j
  have h := congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hz
  rw [Matrix.mul_apply,Fintype.sum_sum_type] at h
  rw [Matrix.mul_apply]
  simpa only [he,pad,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
    mul_zero,sum_const_zero,add_zero] using h

/-- The exterior maps can be arbitrary. The two inserted rectangular maps
are contractions, and the same new core works at every positive exponent. -/
theorem trim (L : Matrix I J K) (M : Matrix J J K) (R : Matrix J I K)
    {d : ℕ} (h : (L*M*R).rank = d) :
    ∃ (U : Matrix J (Fin d) K) (Z : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) J K),
      (∀ i j, v (U i j) ≤ 1) ∧ (∀ i j, v (V i j) ≤ 1) ∧
      L*(U*Z*V)*R = L*M*R ∧
      ∀ p : ℝ, 0 < p → power v p Z ≤ power v p M := by
  obtain ⟨A,ha,-,ha'⟩ := split_inverse v L
  obtain ⟨B,hb,hb',-⟩ := split_inverse v R
  let X := (A*L)*M*(R*B)
  have he : L*X*R = L*M*R := by
    unfold X
    calc
      _ = (L*A*L)*M*(R*B*R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha,hb]
  have hx : X.rank = d := by
    rw [← h]
    apply le_antisymm
    · have h' : X = A*(L*M*R)*B := by simp only [X,Matrix.mul_assoc]
      rw [h']
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [← he]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  clear h
  subst d
  obtain ⟨w,U,V,-,hu,hv,ht,hp⟩ := minimal v X
  refine ⟨U,diagonal w,V,hu,hv,by rw [← ht,he],fun p hp' => ?_⟩
  rw [← hp p hp']
  simpa only [one_mul,NNReal.coe_one,Real.one_rpow] using
    rect_le v p hp' M (A*L) (R*B) ha' hb'

include v in
/-- A square sample of size equal to the rank, with nonzero determinant. -/
theorem rank_panel {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    ∃ a b : Fin X.rank → Fin n, (X.submatrix a b).det ≠ 0 := by
  classical
  obtain ⟨d,A,B,hA,hB,he⟩ := exists_presentation v X
  have hr : X.rank = #{i | d i ≠ 0} := by
    obtain ⟨L,hl⟩ := hA
    obtain ⟨R,hr⟩ := hB
    let φ := v.valuationSubring.subtype
    have ha : L.map φ * A.map φ = 1 := by
      rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have hb : B.map φ * R.map φ = 1 := by
      rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero φ) (map_one φ)]
    rw [he,rank_mul_eq_left_of_det_ne_zero _ _ (det_ne_zero_of_right_inverse hb),
      rank_mul_eq_right_of_det_ne_zero _ _ (det_ne_zero_of_left_inverse ha),
      rank_diagonal,Fintype.card_subtype]
  let s : Set.powersetCard (Fin n) X.rank := ⟨_,hr.symm⟩
  have hs : ∏ i ∈ s.val, d i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => (mem_filter.mp hi).2
  obtain ⟨t,_,ht⟩ := exists_max_image univ
    (fun p : Set.powersetCard (Fin n) X.rank => v (∏ i ∈ p.val, d i)) ⟨s,mem_univ s⟩
  obtain ⟨_,a,b,h⟩ := SmithMax.exists_max_minor v X.rank A d B hA hB t
    (fun p => ht p (mem_univ p))
  rw [← he] at h
  refine ⟨Set.powersetCard.ofFinEmbEquiv.symm a,Set.powersetCard.ofFinEmbEquiv.symm b,?_⟩
  exact v.pos_iff.mp ((v.pos_iff.mpr hs).trans_le ((ht s (mem_univ s)).trans h.ge))

end
end SmithIdeal
