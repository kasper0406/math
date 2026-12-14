import SmithOverlapNetwork

/-! Any tree with at most two incident shared nontrivial cuts per vertex.
Both tensors may branch, including at the same vertex. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra SmithMixed.Flag
open scoped Kronecker

variable (s : E → ℕ) {P : V → Type} [∀ x, Fintype (P x)]
    (S : Tables K owner s P) (N : Bonds K s)

open SmithReductionSpectrum

/-- The subgraph where both flattening ranks exceed one has degree at most two.
The matrices indexed by complete physical assignments repeat equal rows and columns. -/
def OverlapRanks (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    ∃ l k : Ends owner x, l ≠ k ∧ ∀ i ∈ Bridge.rest l k, ∀ side,
      Separates owner i.val.1 side →
      (Matrix.of fun a b => F (splice side a b)).rank ≤ 1 ∨
      (Matrix.of fun a b => H (splice side a b)).rank ≤ 1

theorem CommonCuts.overlap (h : CommonCuts owner r T M s S N)
    (hb : OverlapRanks owner (evaluate owner r T M) (evaluate owner s S N)) :
    SharedPairs owner r s := by
  intro x
  rcases hb x with he | ⟨l,k,hne,hb'⟩
  · exact Or.inl he
  refine Or.inr ⟨l,k,hne,fun i hi => ?_⟩
  obtain ⟨side,hs,⟨a,b,hd⟩,⟨c,d,hf⟩⟩ := h i.val.1
  rcases hb' i hi side hs with hr | ht
  · let W := Matrix.of fun u w => evaluate owner r T M (splice side u w)
    have he : Fintype.card (Fin (r i.val.1)) ≤ 1 :=
      (rank_of_det_ne_zero hd).symm.le.trans ((rank_submatrix_le W a b).trans hr)
    exact Or.inl (by simpa using he)
  let W := Matrix.of fun u w => evaluate owner s S N (splice side u w)
  have he : Fintype.card (Fin (s i.val.1)) ≤ 1 :=
    (rank_of_det_ne_zero hf).symm.le.trans ((rank_submatrix_le W c d).trans ht)
  exact Or.inr (by simpa using he)

theorem CommonCuts.full_add_overlap
    (h : CommonCuts owner r T M s S N) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0)
    (hv : DenseLengths v)
    (hb : SharedPairs owner r s) :
    sInf (fullValues v owner p (evaluate owner (r*s)
      (joinTables owner r s T S) (joinBonds r s M N))) =
      sInf (fullValues v owner p (evaluate owner r T M)) +
      sInf (fullValues v owner p (evaluate owner s S N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := CommonCuts.full owner r T M s S N h
  have ht := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [FullCuts.full_range v owner (r*s) p _ _ h₃ _ ht,
    FullCuts.full_range v owner r p _ _ h₁ i hi, FullCuts.full_range v owner s p _ _ h₂ j hj]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy,he⟩ := FullCuts.add_iff v owner r p T M s S N h₁ h₂ hp
    (widths_pos owner r T M i hi) (widths_pos owner s S N j hj) i j hi hj hv
  exact he.mpr (overlap_test (norm v) hx hy hb)

variable (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K)
theorem TreeIncidence.overlap_product (h : TreeIncidence owner)
    (hb : OverlapRanks owner F H) (hv : DenseLengths v) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct F H) = treeInf v owner p F + treeInf v owner p H := by
  obtain ⟨r,T,M,he,ht⟩ := h.minimal v owner F i hi
  obtain ⟨s,S,N,hf,hu⟩ := h.minimal v owner H j hj
  subst F H
  have hc := TreeIncidence.common owner r T M s S N h ht hu
  have hn := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [← evaluate_physical owner r T M s S N]
  unfold treeInf
  rw [all_eq_full v owner p _ h.cuts hp _ hn,all_eq_full v owner p _ h.cuts hp i hi,
    all_eq_full v owner p _ h.cuts hp j hj]
  exact CommonCuts.full_add_overlap v owner r p T M s S N hc hp i j hi hj hv (hc.overlap owner r T M s S N hb)

variable (w : E → ℝ) (l : ℝ)
theorem TreeIncidence.overlap_price (h : TreeIncidence owner)
    (hb : OverlapRanks owner F H) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l := by
  by_cases hf : F = 0
  · subst F
    have hu : physicalProduct (0 : (∀ x,Q x) → K) H = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct F (0 : (∀ x,P x) → K) = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hh : physicalProduct F H ≠ 0 := fun he =>
    mul_ne_zero hi hj (congrFun he (fun x => (i x,j x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,treePrice_nonzero _ _ _ _ _ hf,
    treePrice_nonzero _ _ _ _ _ hg,← WithBot.coe_add,← mul_add,
    h.overlap_product v owner _ F H hb hv (fun e => div_pos hl (hw e)) i j hi hj]

#print axioms CommonCuts.overlap
#print axioms TreeIncidence.overlap_product
#print axioms TreeIncidence.overlap_price
end
end SmithGauge
