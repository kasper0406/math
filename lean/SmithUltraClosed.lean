import SmithUltraGauge
import SmithResidue
import SmithNecessaryLengths
import Mathlib.Algebra.Polynomial.Lifts

/-! Algebraic closure of the ultralimit field and its residue field.
The root bound also applies over incomplete nonarchimedean fields. -/
namespace SmithGauge.Ultra
open Filter Topology Polynomial Finset IsLocalRing
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem root_bound {P : K[X]} (hp : P.Monic) {b : ℝ≥0} (hb : 1 ≤ b)
    (h : ∀ i < P.natDegree, v (P.coeff i) ≤ b) {x : K} (hx : P.eval x = 0) : v x ≤ b := by
  by_contra! hlt
  have hx1 := hb.trans_lt hlt
  have hx0 : 0 < v x := zero_lt_one.trans hx1
  rw [eval_eq_sum_range,sum_range_succ,← leadingCoeff,hp.leadingCoeff,one_mul] at hx
  have hm : v (∑ i ∈ range P.natDegree, P.coeff i * x^i) < (v x)^P.natDegree := by
    refine v.map_sum_lt' (pow_pos hx0 _) fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [_root_.map_mul,_root_.map_pow]
    calc
      _ < v x * v x ^ i := mul_lt_mul_of_pos_right ((h i hi').trans_lt hlt) (pow_pos hx0 _)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1.le hi'
  rw [eq_neg_of_add_eq_zero_left hx,v.map_neg,_root_.map_pow] at hm
  exact lt_irrefl _ hm

theorem lift_root {R : Type} [CommRing R] {F : Type} [Field F]
    (φ : R →+* F) (hs : Function.Surjective φ)
    (solve : ∀ P : R[X], P.Monic → 0 < P.natDegree → ∃ x, P.eval x = 0) :
    IsAlgClosed F := by
  apply IsAlgClosed.of_exists_root
  intro P hp hi
  have hl : P ∈ Polynomial.lifts φ := (lifts_iff_coeff_lifts _).mpr (fun i => hs _)
  obtain ⟨Q,hq,hn,hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  obtain ⟨x,hx⟩ := solve Q hm (hn.symm ▸ hi.natDegree_pos)
  exact ⟨φ x,by rw [← hq,eval_map_apply,hx,map_zero]⟩

theorem solve [IsAlgClosed K] (P : (Seq v)[X]) (hp : P.Monic) (hd : 0 < P.natDegree) :
    ∃ x, P.eval x = 0 := by
  have he (n) : (P.map (atN v n)).degree ≠ 0 := by
    rw [hp.degree_map]
    exact (natDegree_pos_iff_degree_pos.mp hd).ne'
  choose x hx using fun n => IsAlgClosed.exists_root _ (he n)
  choose b hb using fun i => show ∃ b : ℝ≥0, ∀ n, v (atN v n (P.coeff i)) ≤ b from
    (P.coeff i).property
  let B := max 1 ((range P.natDegree).sup b)
  have hw (n) : v (x n) ≤ B := by
    apply root_bound v (hp.map (atN v n)) (le_max_left _ _) _ (hx n)
    intro i hi
    rw [hp.natDegree_map] at hi
    rw [coeff_map]
    exact (hb i n).trans ((le_sup (mem_range.mpr hi)).trans (le_max_right _ _))
  let y : Seq v := ⟨x,B,hw⟩
  refine ⟨y,eval_ext v fun n => ?_⟩
  rw [← eval_map_apply,map_zero]
  exact hx n

theorem closed [IsAlgClosed K] : IsAlgClosed (Ext v) :=
  lift_root (proj v) Ideal.Quotient.mk_surjective (solve v)

theorem residue_closed [IsAlgClosed K] : IsAlgClosed (Residue v) := by
  apply lift_root (residue v.valuationSubring) residue_surjective
  intro P hp hd
  let f := v.valuationSubring.subtype
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map f)
    (by rw [hp.degree_map]; exact (natDegree_pos_iff_degree_pos.mp hd).ne')
  have hx' : v x ≤ 1 := by
    apply root_bound v (hp.map f) le_rfl _ hx
    intro i _
    rw [coeff_map]
    exact (P.coeff i).property
  let y : v.valuationSubring := ⟨x,hx'⟩
  refine ⟨y,Subtype.ext ?_⟩
  change f (P.eval y) = 0
  rw [← eval_map_apply]
  exact hx

theorem residue_ext_closed [IsAlgClosed K] : IsAlgClosed (Residue (norm v)) := by
  let : IsAlgClosed (Ext v) := closed v
  exact residue_closed (norm v)

#print axioms closed
#print axioms residue_ext_closed
end
end SmithGauge.Ultra
