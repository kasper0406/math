import SmithReductionSpectrum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A matching proof of the ideal inequality for Smith costs.
We allow different input and output dimensions, singular matrices, and arbitrary
positive real exponents. The valuation need not be discrete. -/
namespace SmithIdeal
open Matrix SmithReductionSpectrum Finset
open scoped NNReal
noncomputable section

variable {K I J : Type*} [Field K] (v : Valuation K ℝ≥0)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- In a factorization of a diagonal matrix through a second diagonal,
each nonzero output can be assigned its own intermediate coordinate. The
left bound uses the actual entry in that row. -/
theorem match_diag (e : I → K) (d : J → K) (A : Matrix I J K) (B : Matrix J I K)
    (h : diagonal e = A * diagonal d * B) (b : ℝ≥0) (hb : ∀ i j, v (B i j) ≤ b) :
    ∃ f : {i // e i ≠ 0} → J, Function.Injective f ∧
      ∀ i, v (e i.val) ≤ v (A i.val (f i)) * v (d (f i)) * b := by
  classical
  let t (i : {i // e i ≠ 0}) := univ.filter (fun j => v (e i.val) ≤ v (A i.val j) * v (d j) * b)
  suffices hh : ∀ s : Finset {i // e i ≠ 0}, s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    exact ⟨f,hf,fun i => (mem_filter.mp (hm i)).2⟩
  intro s
  let r : s → I := fun i => i.val.val
  let u := s.biUnion t
  let C := B.submatrix id r
  let F := C.submatrix (fun j : u => j.val) id
  have inj : Function.Injective F.mulVecLin := by
    intro x y heq
    by_contra hn
    let z := x - y
    have hz : F *ᵥ z = 0 := by
      rw [show z = x-y from rfl, mulVec_sub]
      exact sub_eq_zero.mpr heq
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (show z ≠ 0 from sub_ne_zero.mpr hn)
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => v (z j)) ⟨k,mem_univ _⟩
    have hp : 0 < v (z i) := (v.pos_iff.mpr hk).trans_le (hi k (mem_univ _))
    have hr : Function.Injective r := fun _ _ he => Subtype.ext (Subtype.ext he)
    have hsub := congrArg (fun M => M.submatrix r r) h
    rw [submatrix_diagonal _ _ hr, submatrix_mul _ _ r id r Function.bijective_id] at hsub
    have hzi := congrArg (fun M => (M *ᵥ z) i) hsub
    rw [mulVec_diagonal, ← mulVec_mulVec] at hzi
    have hx : 0 < v (e (r i) * z i) :=
      v.pos_iff.mpr (mul_ne_zero i.val.property (v.pos_iff.mp hp))
    change e (r i) * z i = ∑ j, (A * diagonal d) (r i) j * (C *ᵥ z) j at hzi
    refine (lt_irrefl (v (e (r i) * z i))) ?_
    conv_lhs => rw [hzi]
    apply v.map_sum_lt hx.ne'
    intro j _
    by_cases hj : j ∈ u
    · have h0 : (C *ᵥ z) j = 0 := congrFun hz ⟨j,hj⟩
      rw [h0,mul_zero,map_zero]
      exact hx
    have hlt : v (A (r i) j) * v (d j) * b < v (e (r i)) :=
      lt_of_not_ge fun ha => hj (mem_biUnion.mpr ⟨i.val,i.property,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
    have hc : v ((C *ᵥ z) j) ≤ b * v (z i) := by
      apply v.map_sum_le
      intro l _
      rw [map_mul]
      exact mul_le_mul' (hb j (r l)) (hi l (mem_univ _))
    rw [mul_diagonal,map_mul,map_mul,map_mul]
    exact (mul_le_mul_right hc _).trans_lt (by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hlt hp)
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective inj)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem bound_mul {T : Type*} (A : Matrix I T K) (B : Matrix T J K) [Fintype T]
    {a b : ℝ≥0} (ha : ∀ i j, v (A i j) ≤ a) (hb : ∀ i j, v (B i j) ≤ b) :
    ∀ i j, v ((A * B) i j) ≤ a*b := by
  intro i j
  rw [Matrix.mul_apply]
  apply v.map_sum_le
  intro k _
  rw [map_mul]
  exact mul_le_mul' (ha i k) (hb k j)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem integral (A : Matrix I J v.valuationSubring) :
    ∀ i j, v ((A.map v.valuationSubring.subtype) i j) ≤ 1 :=
  fun i j => (A i j).property

/-- Each nonzero output singular number is bounded by the magnitudes of
the two maps times a different input singular number. -/
theorem match_smith (M : Matrix J J K) (U : Matrix I J K) (V : Matrix J I K)
    {a b : ℝ≥0} (hu : ∀ i j, v (U i j) ≤ a) (hv : ∀ i j, v (V i j) ≤ b)
    {d : J → K} {e : I → K} (hd : Presents v M d) (he : Presents v (U*M*V) e) :
    ∃ f : {i // e i ≠ 0} → J, Function.Injective f ∧
      ∀ i, v (e i.val) ≤ (a*b) * v (d (f i)) := by
  obtain ⟨A,B,_,_,hm⟩ := hd
  obtain ⟨C,D,⟨L,hl⟩,⟨R,hr⟩,h⟩ := he
  let φ := v.valuationSubring.subtype
  let X := L.map φ * U * A.map φ
  let Y := B.map φ * V * R.map φ
  have hx : ∀ i j, v (X i j) ≤ a := by
    simpa only [one_mul,mul_one] using
      bound_mul v _ _ (bound_mul v _ _ (integral v L) hu) (integral v A)
  have hy : ∀ i j, v (Y i j) ≤ b := by
    simpa only [one_mul,mul_one] using
      bound_mul v _ _ (bound_mul v _ _ (integral v B) hv) (integral v R)
  have hf : diagonal e = X * diagonal d * Y := by
    calc
      _ = L.map φ * (U*M*V) * R.map φ := by
        rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.map_mul,hl,
          Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.one_mul,
          Matrix.mul_assoc,← Matrix.map_mul,hr,Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.mul_one]
      _ = _ := by rw [hm]; simp only [X,Y,φ,Matrix.mul_assoc]
  obtain ⟨f,hi,hh⟩ := match_diag v e d X Y hf b hy
  refine ⟨f,hi,fun i => (hh i).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_left (mul_le_mul_left (hx _ _) _) _

theorem power_le (p : ℝ) (hp : 0 < p) (M : Matrix J J K) (U : Matrix I J K) (V : Matrix J I K)
    {a b : ℝ≥0} (hu : ∀ i j, v (U i j) ≤ a) (hv : ∀ i j, v (V i j) ≤ b) :
    power v p (U*M*V) ≤ ((a*b : ℝ≥0) : ℝ)^p * power v p M := by
  classical
  obtain ⟨d,hd⟩ := exists_presentation v M
  obtain ⟨e,he⟩ := exists_presentation v (U*M*V)
  obtain ⟨f,hi,hh⟩ := match_smith v M U V hu hv hd he
  rw [power_presented v p _ e he, power_presented v p _ d hd]
  let g (j : J) := (v (d j) : ℝ)^p
  have hsum : ∑ i : {i // e i ≠ 0}, (v (e i.val) : ℝ)^p = ∑ i, (v (e i) : ℝ)^p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro i hi
    have hz : e i = 0 := by_contra fun h => hi ⟨⟨i,h⟩,rfl⟩
    rw [hz,map_zero,NNReal.coe_zero,Real.zero_rpow hp.ne']
  rw [← hsum]
  calc
    _ ≤ ∑ i, ((a*b : ℝ≥0) : ℝ)^p * g (f i) := by
      apply sum_le_sum
      intro i _
      unfold g
      rw [← Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),← NNReal.coe_mul]
      exact Real.rpow_le_rpow (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (hh i)) hp.le
    _ ≤ _ := by
      rw [← Finset.mul_sum,← sum_image hi.injOn]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun j _ _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

/-- The entrywise maximum as a nonnegative real, also for empty rectangles. -/
def peak (A : Matrix I J K) : ℝ≥0 := univ.sup fun z : I × J => v (A z.1 z.2)

omit [DecidableEq I] [DecidableEq J] in
theorem le_peak (A : Matrix I J K) (i : I) (j : J) : v (A i j) ≤ peak v A :=
  Finset.le_sup (f := fun z : I × J => v (A z.1 z.2)) (mem_univ (i,j))

omit [DecidableEq I] [DecidableEq J] in
theorem peak_le (A : Matrix I J K) {a : ℝ≥0} (ha : ∀ i j, v (A i j) ≤ a) : peak v A ≤ a :=
  Finset.sup_le fun z _ => ha z.1 z.2

def pad (T : Matrix I J K) : Matrix (I ⊕ J) (I ⊕ J) K := fromBlocks 0 T 0 0

def rect (p : ℝ) (T : Matrix I J K) : ℝ := power v p (pad T)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every realization, even a singular one, has at least this cost. -/
theorem rect_le (p : ℝ) (hp : 0 < p) (M : Matrix S S K) (U : Matrix I S K) (V : Matrix S J K)
    {a b : ℝ≥0} (hu : ∀ i j, v (U i j) ≤ a) (hv : ∀ i j, v (V i j) ≤ b) :
    rect v p (U*M*V) ≤ ((a*b : ℝ≥0) : ℝ)^p * power v p M := by
  let X : Matrix (I ⊕ J) S K := Matrix.of fun i j => Sum.elim (fun k => U k j) (fun _ => 0) i
  let Y : Matrix S (I ⊕ J) K := Matrix.of fun i j => Sum.elim (fun _ => 0) (V i) j
  have hx : ∀ i j, v (X i j) ≤ a := by
    rintro (i|i) j
    · exact hu i j
    · exact (map_zero v).trans_le zero_le
  have hy : ∀ i j, v (Y i j) ≤ b := by
    rintro i (j|j)
    · exact (map_zero v).trans_le zero_le
    · exact hv i j
  have he : pad (U*M*V) = X*M*Y := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,pad,X,Y]
  rw [rect,he]
  exact power_le v p hp M X Y hx hy

open scoped Classical in
/-- An integral factorization through a diagonal with no zero entries.
All positive power sums agree simultaneously. -/
theorem core (T : Matrix I J K) :
    ∃ (d : I ⊕ J → K) (U : Matrix I {i // d i ≠ 0} K) (V : Matrix {i // d i ≠ 0} J K),
      let D := diagonal (fun i : {i // d i ≠ 0} => d i.val)
      (∀ i j, v (U i j) ≤ 1) ∧ (∀ i j, v (V i j) ≤ 1) ∧ T = U*D*V ∧
      (∀ p : ℝ, 0 < p → rect v p T = power v p D) ∧ Presents v (pad T) d := by
  classical
  obtain ⟨d,h⟩ := exists_presentation v (pad T)
  have he := h
  obtain ⟨A,B,_,_,hm⟩ := h
  let φ := v.valuationSubring.subtype
  let U := (A.map φ).submatrix Sum.inl (fun j : {i // d i ≠ 0} => j.val)
  let V := (B.map φ).submatrix (fun j : {i // d i ≠ 0} => j.val) Sum.inr
  let w := fun i : {i // d i ≠ 0} => d i.val
  refine ⟨d,U,V,fun i j => integral v A _ _,fun i j => integral v B _ _,?_,?_,he⟩
  · ext i j
    have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hm
    change T i j = _ at hh
    rw [hh,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro k hk
    have hz : d k = 0 := by_contra fun h => hk ⟨⟨k,h⟩,rfl⟩
    rw [hz,mul_zero,zero_mul]
  · intro p hp
    have hd : Presents v (diagonal w) w :=
      ⟨1,1,⟨1,Matrix.one_mul _⟩,⟨1,Matrix.one_mul _⟩,by simp⟩
    rw [rect,power_presented v p _ d he,power_presented v p _ w hd]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro k hk
    have hz : d k = 0 := by_contra fun h => hk ⟨⟨k,h⟩,rfl⟩
    rw [hz,map_zero,NNReal.coe_zero,Real.zero_rpow hp.ne']

open scoped Classical in
theorem core_rank (T : Matrix I J K) (d : I ⊕ J → K) (h : Presents v (pad T) d) :
    Fintype.card {i // d i ≠ 0} = T.rank := by
  obtain ⟨A,B,⟨L,hl⟩,⟨R,hr⟩,hm⟩ := h
  let φ := v.valuationSubring.subtype
  have ha : L.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hb : B.map φ * R.map φ = 1 := by
    rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hpad : (pad T).rank = T.rank := by
    apply le_antisymm
    · let X : Matrix (I ⊕ J) I K :=
        Matrix.of fun i j => Sum.elim (fun k => (1 : Matrix I I K) k j) (fun _ => 0) i
      let Y : Matrix J (I ⊕ J) K :=
        Matrix.of fun i j => Sum.elim (fun _ => 0) ((1 : Matrix J J K) i) j
      have he : pad T = X*T*Y := by
        ext i j
        cases i <;> cases j <;> simp [Matrix.mul_apply,pad,X,Y,Matrix.one_apply]
      rw [he]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · exact rank_submatrix_le (pad T) Sum.inl Sum.inr
  rw [← hpad,hm,rank_mul_eq_left_of_det_ne_zero _ _ (det_ne_zero_of_right_inverse hb),
    rank_mul_eq_right_of_det_ne_zero _ _ (det_ne_zero_of_left_inverse ha),rank_diagonal]

theorem diagonal_presents (f : I → K) : Presents v (diagonal f) f :=
  ⟨1,1,⟨1,Matrix.one_mul _⟩,⟨1,Matrix.one_mul _⟩,by simp⟩

/-- Every realization can be replaced by a single diagonal bond of the
actual flattening rank. Equalities are simultaneous over all exponents. -/
theorem minimal (T : Matrix I J K) :
    ∃ (d : Fin T.rank → K) (U : Matrix I (Fin T.rank) K) (V : Matrix (Fin T.rank) J K),
      (∀ i, d i ≠ 0) ∧ (∀ i j, v (U i j) ≤ 1) ∧ (∀ i j, v (V i j) ≤ 1) ∧
      T = U * diagonal d * V ∧ (∀ p : ℝ, 0 < p → rect v p T = power v p (diagonal d)) := by
  classical
  obtain ⟨d,U,V,hu,hv,he,hp,hd⟩ := core v T
  let σ := (Fintype.equivFinOfCardEq (core_rank v T d hd)).symm
  let w := fun i : {i // d i ≠ 0} => d i.val
  refine ⟨w ∘ σ,U.submatrix id σ,V.submatrix σ id,fun i => (σ i).property,
    fun i j => hu i (σ j), fun i j => hv (σ i) j,?_,?_⟩
  · rw [← submatrix_diagonal_equiv,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
    exact he
  · intro p h
    rw [hp p h,power_presented v p _ _ (diagonal_presents v w),power_presented v p _ _ (diagonal_presents v (w ∘ σ))]
    exact (Equiv.sum_comp σ (fun i => (v (w i) : ℝ)^p)).symm

#print axioms match_diag
#print axioms match_smith
#print axioms power_le
#print axioms rect_le
#print axioms core_rank
#print axioms minimal
end
end SmithIdeal
