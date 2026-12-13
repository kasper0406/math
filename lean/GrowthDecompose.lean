import GrowthExact
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FinCases

/-! A constant overhead reduction to nilpotent cyclic products. -/
namespace GrowthDecompose
open Matrix GrowthExact Finset
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- A nonzero entry must strictly increase the level along a matrix path. -/
theorem level_nil (A : Matrix ι ι 𝕜) (d : ι → ℕ)
    (h : ∀ i j, d i ≤ d j → A i j = 0) : IsNilpotent A := by
  have he (k : ℕ) (i j : ι) (hi : d i < k) : (A^k) i j = 0 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply sum_eq_zero
      intro l _
      rcases le_or_gt (d i) (d l) with hl | hl
      · rw [h i l hl, zero_mul]
      · rw [ih l (by omega), mul_zero]
  refine ⟨univ.sup d + 1, ?_⟩
  ext i j : 1
  exact he _ i j (Nat.lt_succ_of_le (Finset.le_sup (mem_univ i)))

/-- The diagonal is supplied by a square-zero matrix with equal rows.
The remaining strict triangular parts are each nilpotent. -/
theorem trace_zero_sum (A : Matrix ι ι 𝕜) (h : A.trace = 0) :
    ∃ B C D : Matrix ι ι 𝕜, IsNilpotent B ∧ IsNilpotent C ∧ IsNilpotent D ∧ B+C+D=A := by
  let d := fun i => (Fintype.equivFin ι i).val
  let B : Matrix ι ι 𝕜 := Matrix.of fun _ j => A j j
  let C : Matrix ι ι 𝕜 := Matrix.of fun i j => if d j < d i then A i j - A j j else 0
  let D : Matrix ι ι 𝕜 := Matrix.of fun i j => if d i < d j then A i j - A j j else 0
  refine ⟨B,C,D,?_,?_,?_,?_⟩
  · refine ⟨2, ?_⟩
    rw [sq]
    ext i j : 1
    change ∑ k, A k k * A j j = 0
    rw [← sum_mul, show ∑ k, A k k = 0 from h, zero_mul]
  · apply level_nil _ d
    intro i j hij
    exact ite_eq_right (not_lt.mpr hij)
  · apply level_nil _ (fun i => Fintype.card ι - d i)
    intro i j hij
    have hi : d i < Fintype.card ι := (Fintype.equivFin ι i).isLt
    have hj : d j < Fintype.card ι := (Fintype.equivFin ι j).isLt
    exact ite_eq_right (by omega)
  · ext i j : 1
    simp only [B,C,D, Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy (d i) (d j) with hl | he | hr
    · rw [ite_eq_right (not_lt.mpr hl.le), ite_eq_left hl]
      ring
    · have h' : i = j := (Fintype.equivFin ι).injective (Fin.ext he)
      simp [h']
    · rw [ite_eq_left hr, ite_eq_right (not_lt.mpr hr.le)]
      ring

/-- Split M into two units, controlling a single matrix entry after
multiplication on the right. Only finitely many scalar shifts are bad. -/
theorem split_unit (p : ι) (M D : Matrix ι ι 𝕜) (hd : D p p ≠ 0) :
    ∃ X : Bool → Matrix ι ι 𝕜, X true + X false = M ∧
      ∀ b, IsUnit (X b) ∧ (X b * D) p p ≠ 0 := by
  obtain ⟨a,ha⟩ := (((Matrix.finite_spectrum M).insert (0:𝕜)).insert
    ((M*D) p p / D p p)).exists_notMem
  simp only [Set.mem_insert_iff, not_or] at ha
  have hu := (spectrum.notMem_iff.mp ha.2.2).neg
  rw [Algebra.algebraMap_eq_smul_one, neg_sub] at hu
  let X := fun b : Bool => if b then M - a • (1 : Matrix ι ι 𝕜) else a • (1 : Matrix ι ι 𝕜)
  refine ⟨X, sub_add_cancel _ _, ?_⟩
  rintro (_|_)
  · refine ⟨?_, ?_⟩
    · have he := (isUnit_iff_ne_zero.mpr ha.2.1).map (algebraMap 𝕜 (Matrix ι ι 𝕜))
      rw [Algebra.algebraMap_eq_smul_one] at he
      exact he
    · change (a • (1 : Matrix ι ι 𝕜) * D) p p ≠ 0
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero ha.2.1 hd
  · refine ⟨hu, ?_⟩
    change ((M - a • (1 : Matrix ι ι 𝕜)) * D) p p ≠ 0
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_ne_zero]
    exact fun h => ha.1 ((eq_div_iff hd).mpr h.symm)

theorem pullback (A D : Matrix ι ι 𝕜) (hD : IsUnit D) (h : (A*D).trace = 0) :
    ∃ B C F : Matrix ι ι 𝕜, IsNilpotent (B*D) ∧ IsNilpotent (C*D) ∧
      IsNilpotent (F*D) ∧ B+C+F=A := by
  obtain ⟨B,C,F,hb,hc,hf,hs⟩ := trace_zero_sum (A*D) h
  obtain ⟨u,rfl⟩ := hD
  refine ⟨B * u.inv, C * u.inv, F * u.inv, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hb
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hc
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hf
  · rw [← Matrix.add_mul, ← Matrix.add_mul, hs, Matrix.mul_assoc, u.val_inv, Matrix.mul_one]

theorem single_nil (p : ι) (D : Matrix ι ι 𝕜) (h : D p p = 0) :
    IsNilpotent (Matrix.single p p 1 * D) := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  have he : e * D * e = 0 := by
    ext i j : 1
    by_cases hj : j = p
    · subst j
      rw [show e = Matrix.single p p 1 from rfl, mul_single_apply_same]
      by_cases hi : i = p
      · subst i
        rw [single_mul_apply_same, h, mul_zero, zero_mul, Matrix.zero_apply]
      · rw [single_mul_apply_of_ne _ _ _ _ _ hi, zero_mul, Matrix.zero_apply]
    · exact mul_single_apply_of_ne _ _ _ _ _ hj _
  refine ⟨2, ?_⟩
  rw [sq, ← Matrix.mul_assoc, he, Matrix.zero_mul]

/-- For good B and C, one scalar moves through the three factors.
Three nilpotent products are used in the first factor and one square-zero
product in each of the other two. -/
theorem row (p : ι) (A B C : Matrix ι ι 𝕜)
    (hu : IsUnit (B*C)) (hb : (B*C) p p ≠ 0) (hc : C p p ≠ 0) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    let t := (A * (B*C)).trace
    ∃ X Y Z : Fin 5 → Matrix ι ι 𝕜,
      (∀ i, IsNilpotent (X i * (Y i * Z i))) ∧
      (∑ i, term (X i) (Y i) (Z i)) + t • term e e e = term A B C := by
  intro e t
  let a := t / (B*C) p p
  let b := t / C p p
  have ha : a * (B*C) p p = t := div_mul_cancel₀ _ hb
  have hb' : b * C p p = t := div_mul_cancel₀ _ hc
  have ht : ((A-a • e) * (B*C)).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul,
      show e = Matrix.single p p 1 from rfl, trace_single_mul, smul_eq_mul,
      one_mul, ha]
    exact sub_self _
  obtain ⟨L,M,N,hL,hM,hN,hS⟩ := pullback _ _ hu ht
  have h2 : IsNilpotent (e * ((a • B - b • e) * C)) := by
    apply single_nil p
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ha,
      show e = Matrix.single p p 1 from rfl, single_mul_apply_same, one_mul, hb', sub_self]
  have h3 : IsNilpotent (e * (e * (b • C - t • e))) := by
    apply single_nil p
    rw [show e = Matrix.single p p 1 from rfl, single_mul_apply_same, one_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb']
    simp
  refine ⟨![L,M,N,e,e], ![B,B,B,a • B - b • e,e], ![C,C,C,C,b • C - t • e], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hL
    · exact hM
    · exact hN
    · exact h2
    · exact h3
  · rw [Fin.sum_univ_five]
    change term L B C + term M B C + term N B C + term e (a • B - b • e) C +
      term e e (b • C - t • e) + t • term e e e = term A B C
    ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    have h := congrArg (fun D => D i m) hS
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, term_apply] at h ⊢
    linear_combination B j n * C k l * h

omit [Fintype ι] [DecidableEq ι] in
private theorem term_add₂ (A B B' C : Matrix ι ι 𝕜) :
    term A B C + term A B' C = term A (B+B') C := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [Matrix.add_apply, term_apply, add_mul, mul_add]

omit [Fintype ι] [DecidableEq ι] in
private theorem term_add₃ (A B C C' : Matrix ι ι 𝕜) :
    term A B C + term A B C' = term A B (C+C') := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [Matrix.add_apply, term_apply, mul_add]

/-- Every input term splits into four good terms by two scalar
shifts, each split preserving the full trilinear tensor exactly. -/
theorem one_term (p : ι) (A B C : Matrix ι ι 𝕜) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    ∃ X Y Z : Bool × Bool × Fin 5 → Matrix ι ι 𝕜,
      (∀ i, IsNilpotent (X i * (Y i * Z i))) ∧
      (∑ i, term (X i) (Y i) (Z i)) + (term A B C).trace • term e e e = term A B C := by
  intro e
  obtain ⟨C',hC,hc⟩ := split_unit p C 1 (by simp)
  have hc' (i) : C' i p p ≠ 0 := by simpa only [Matrix.mul_one] using (hc i).2
  choose B' hB hb using fun i => split_unit p B (C' i) (hc' i)
  choose X Y Z hN hE using fun i j =>
    row p A (B' i j) (C' i) (((hb i j).1).mul (hc i).1) (hb i j).2 (hc' i)
  have hs : ∑ i, ∑ j, term A (B' i j) (C' i) = term A B C := by
    simp only [Fintype.sum_bool, term_add₂, hB, term_add₃, hC]
  have ht := congrArg Matrix.trace hs
  simp only [trace_sum, term_trace] at ht
  refine ⟨fun i => X i.1 i.2.1 i.2.2, fun i => Y i.1 i.2.1 i.2.2,
    fun i => Z i.1 i.2.1 i.2.2, fun i => hN i.1 i.2.1 i.2.2, ?_⟩
  simp only [Fintype.sum_prod_type, term_trace, ← ht, Finset.sum_smul, ← sum_add_distrib]
  exact Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => hE i j) hs

/-- An exact R-term multiplication identity becomes an exact formula
with 20R nilpotent cyclic products and a single canonical term. -/
theorem formula (p : ι) (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∃ X Y Z : τ × Bool × Bool × Fin 5 → Matrix ι ι 𝕜,
      (∀ t, IsNilpotent (X t * (Y t * Z t))) ∧
      (∑ t, term (X t) (Y t) (Z t)) +
        term (((Fintype.card ι : 𝕜)^3) • Matrix.single p p 1)
          (Matrix.single p p 1) (Matrix.single p p 1) = 1 := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  choose X Y Z hN hE using fun t => one_term p (A t) (B t) (C t)
  have ht : ∑ t, (term (A t) (B t) (C t)).trace = (Fintype.card ι : 𝕜)^3 := by
    rw [← trace_sum, hid, trace_one, Fintype.card_prod, Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul]
    ring
  have he (a : 𝕜) : term (a • e) e e = a • term e e e := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    simp only [term_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨fun t => X t.1 t.2, fun t => Y t.1 t.2, fun t => Z t.1 t.2,
    fun t => hN t.1 t.2, ?_⟩
  rw [Fintype.sum_prod_type, he, ← ht, Finset.sum_smul, ← sum_add_distrib]
  exact Eq.trans (sum_congr rfl fun t _ => hE t) hid

#print axioms trace_zero_sum
#print axioms split_unit
#print axioms row
#print axioms one_term
#print axioms formula
end
end GrowthDecompose
