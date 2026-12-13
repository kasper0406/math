import SmithCompound
import SmithGap
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! Reduction of normalized diagonal products at a strict Smith gap. -/
namespace SmithReduction
open Finset IsLocalRing
open scoped NNReal
noncomputable section

variable {K ι : Type*} [Field K] (v : Valuation K ℝ≥0)
/-- The nonzero residue test in the valuation ring of a real-valued
nonarchimedean absolute value. -/
theorem residue_ne_zero_iff (z : v.valuationSubring) :
    residue v.valuationSubring z ≠ 0 ↔ v (z : K) = 1 := by
  rw [ne_eq, residue_eq_zero_iff, v.mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h => le_antisymm z.property h, fun h => h.ge⟩

variable (d : ι → K) (hd : ∀ i, d i ≠ 0)

include hd in
theorem prodPos (s : Finset ι) : 0 < v (∏ i ∈ s, d i) :=
  v.pos_iff.mpr (prod_ne_zero_iff.mpr (fun i _ => hd i))

include hd in
theorem logProd (s : Finset ι) :
    Real.log (v (∏ i ∈ s, d i)) = ∑ i ∈ s, Real.log (v (d i)) := by
  rw [map_prod, NNReal.coe_prod]
  exact Real.log_prod fun i _ => (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))).ne'

/-- The normalized product indexed by t in coordinates where s is maximal. -/
def normalized (s t : Finset ι) (h : v (∏ i ∈ t, d i) ≤ v (∏ i ∈ s, d i)) :
    v.valuationSubring :=
  ⟨(∏ i ∈ t, d i) / (∏ i ∈ s, d i), by
    rw [v.mem_valuationSubring_iff, v.map_div]
    exact (div_le_one₀ (prodPos v d hd s)).mpr h⟩

/-- No gap assumption is required for the general reduction rule. -/
theorem reductionRule (s t : Finset ι) (h : v (∏ i ∈ t, d i) ≤ v (∏ i ∈ s, d i)) :
    residue v.valuationSubring (normalized v d hd s t h) ≠ 0 ↔
      (∑ i ∈ t, Real.log (v (d i))) = ∑ i ∈ s, Real.log (v (d i)) := by
  rw [residue_ne_zero_iff, ← logProd v d hd t, ← logProd v d hd s,
    Real.log_injOn_pos.eq_iff (NNReal.coe_pos.mpr (prodPos v d hd t))
      (NNReal.coe_pos.mpr (prodPos v d hd s)), NNReal.coe_inj]
  change v ((∏ i ∈ t, d i) / (∏ i ∈ s, d i)) = 1 ↔ _
  rw [v.map_div, div_eq_one_iff_eq (prodPos v d hd s).ne']

include hd in
theorem top (s t : Finset ι) (hc : t.card = s.card)
    (hg : ∀ i ∈ s, ∀ j ∉ s, v (d j) < v (d i)) :
    v (∏ i ∈ t, d i) ≤ v (∏ i ∈ s, d i) := by
  by_cases he : t = s
  · exact he ▸ le_rfl
  · apply le_of_lt
    rw [← NNReal.coe_lt_coe, map_prod, map_prod, NNReal.coe_prod, NNReal.coe_prod]
    exact SmithGap.strictTopProduct (fun i => (v (d i) : ℝ))
      (fun i => NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))) s t
      (fun i hi j hj => NNReal.coe_lt_coe.mpr (hg i hi j hj)) hc he

include hd in
theorem logGap (s : Finset ι) (hg : ∀ i ∈ s, ∀ j ∉ s, v (d j) < v (d i)) :
    ∀ i ∈ s, ∀ j ∉ s, Real.log (v (d j)) < Real.log (v (d i)) := by
  intro i hi j hj
  exact Real.log_lt_log (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd j)))
    (NNReal.coe_lt_coe.mpr (hg i hi j hj))

section transform
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Passing from integral normalized products back to the original field
shows exactly which entries attain the upper bound after changing bases. -/
theorem entry (D : U → K) (c : K) (h : c ≠ 0)
    (N : U → v.valuationSubring) (hn : ∀ i, (N i : K) = D i / c)
    (A B : Matrix U U v.valuationSubring) (i j : U) :
    let E := A.map v.valuationSubring.subtype * Matrix.diagonal D *
      B.map v.valuationSubring.subtype
    let r := residue v.valuationSubring
    v (E i j) ≤ v c ∧
      (v (E i j) = v c ↔
        (A.map r * Matrix.diagonal (fun q => r (N q)) * B.map r) i j ≠ 0) := by
  intro E r
  let M := A * Matrix.diagonal N * B
  have he : (M i j : K) = E i j / c := by
    change v.valuationSubring.subtype (M i j) = _
    unfold M E
    rw [Matrix.mul_apply, Matrix.mul_apply, div_eq_mul_inv, sum_mul]
    simp only [Matrix.mul_diagonal, Matrix.map_apply, map_sum, map_mul]
    refine sum_congr rfl ?_
    intro u _
    have hnu : v.valuationSubring.subtype (N u) = D u / c := hn u
    rw [hnu]
    ring
  have hr : r (M i j) =
      (A.map r * Matrix.diagonal (fun q => r (N q)) * B.map r) i j := by
    unfold M
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.map_apply, map_sum, map_mul]
  have hm := (v.mem_valuationSubring_iff _).mp (M i j).property
  rw [he, v.map_div, div_le_one₀ (v.pos_iff.mpr h)] at hm
  refine ⟨hm, ?_⟩
  rw [← hr, residue_ne_zero_iff, he, v.map_div, div_eq_one_iff_eq (v.ne_zero_iff.mpr h)]

end transform

open SmithCompound
variable [LinearOrder ι] [Fintype ι]

include hd in
/-- At a strict gap in Smith coordinates, the maximal minors in any
integrally invertible bases have joint maximum slope equal to the sum
of the two separate maxima. The last exterior power is included. -/
theorem splitCompound (k : ℕ) (p : Set.powersetCard ι k)
    (hg : ∀ i ∈ p.val, ∀ j ∉ p.val, v (d j) < v (d i))
    (A B : Matrix ι ι v.valuationSubring) (hA : ∃ L, L * A = 1) (hB : ∃ R, B * R = 1)
    (a b : Set.powersetCard ι k → ℝ) :
    let M := A.map v.valuationSubring.subtype * Matrix.diagonal d *
      B.map v.valuationSubring.subtype
    let E := compound k M
    let D := v (∏ i ∈ p.val, d i)
    (∀ i j, v (E i j) ≤ D) ∧ ∃ x y : ℝ,
      IsGreatest {r | ∃ i j, v (E i j) = D ∧ a i = r} x ∧
      IsGreatest {r | ∃ i j, v (E i j) = D ∧ b j = r} y ∧
      IsGreatest {r | ∃ i j, v (E i j) = D ∧ a i + b j = r} (x+y) := by
  intro M E D
  let f : Set.powersetCard ι k → Finset ι := Subtype.val
  have hc : ∀ q, (f q).card = (f p).card :=
    fun q => (show (f q).card = k from q.property).trans (Eq.symm p.property)
  let t (q : Set.powersetCard ι k) := ∏ i ∈ f q, d i
  have htop : ∀ q, v (t q) ≤ v (t p) := fun q => top v d hd (f p) (f q) (hc q) hg
  let N := fun q => normalized v d hd (f p) (f q) (htop q)
  let r := residue v.valuationSubring
  let C := (compound k A).map r
  let F := (compound k B).map r
  let z := fun q => r (N q)
  have he (i j) : v (E i j) ≤ D ∧
      (v (E i j) = D ↔ (C * Matrix.diagonal z * F) i j ≠ 0) := by
    unfold E M
    rw [compound_smith, compound_map, compound_map]
    exact entry v t (t p) (v.pos_iff.mp (prodPos v d hd (f p))) N (fun _ => rfl)
      (compound k A) (compound k B) i j
  refine ⟨fun i j => (he i j).1, ?_⟩
  obtain ⟨L,hL⟩ := hA
  obtain ⟨R,hR⟩ := hB
  obtain ⟨x,hx⟩ := isGreatest_column k r A L hL p a
  obtain ⟨y,hy⟩ := isGreatest_row k r B R hR p b
  obtain ⟨i,hi⟩ := exists_minor_column k r A L hL p
  obtain ⟨j,hj⟩ := exists_minor_row k r B R hR p
  have hx0 : IsGreatest {r : ℝ | ∃ i, C i p ≠ 0 ∧ (0 : ℝ) = r} 0 := by
    refine ⟨⟨i,hi,rfl⟩, ?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact le_rfl
  have hy0 : IsGreatest {r : ℝ | ∃ j, F p j ≠ 0 ∧ (0 : ℝ) = r} 0 := by
    refine ⟨⟨j,hj,rfl⟩, ?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact le_rfl
  have split := SmithGap.splitWedge (fun i => Real.log (v (d i))) f Subtype.val_injective p
    z hc (logGap v d hd (f p) hg) (fun q => reductionRule v d hd (f p) (f q) (htop q)) C F
  refine ⟨x, y, ?_, ?_, ?_⟩
  · simpa only [fun i j => (he i j).2, add_zero] using split a (fun _ => 0) x 0 hx hy0
  · simpa only [fun i j => (he i j).2, zero_add] using split (fun _ => 0) b 0 y hx0 hy
  · simpa only [fun i j => (he i j).2] using split a b x y hx hy

#print axioms reductionRule
#print axioms entry
#print axioms splitCompound

end
end SmithReduction
