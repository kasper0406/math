import SmithDescentWitness

/-! Distinct residue nodes and independence of the reduced basis
suffice for the sharper interpolation bound. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation K ℝ≥0)
    (w : Valuation L ℝ≥0) (hφ : ∀ x,w (algebraMap K L x) = v x)

theorem nodes {m : ℕ} (a : Fin m ↪ Residue v) :
    ∃ t : Fin m → K, (∀ i, v (t i) ≤ 1) ∧ ∀ i j, i ≠ j → v (t i - t j) = 1 := by
  choose t ht using (fun i => residue_surjective (a i))
  refine ⟨fun i => t i,fun i => (t i).property,fun i j he => ?_⟩
  apply (SmithReduction.residue_ne_zero_iff v (t i - t j)).mp
  rw [map_sub,ht,ht]
  exact sub_ne_zero.mpr (a.injective.ne he)

variable {I : Type} [Fintype I] (b : Module.Basis I K L) (hu : ∀ i, w (b i) ≤ 1)

def Independent (hφ : ∀ x,w (algebraMap K L x) = v x) (hu : ∀ i, w (b i) ≤ 1) :=
  ∀ c : I → v.valuationSubring, (∃ i, c i = 1) →
    ∑ i, residue w.valuationSubring (mapRing v w (algebraMap K L) hφ (c i)) *
      residue w.valuationSubring ⟨b i,hu i⟩ ≠ 0

theorem contractive (h : Independent v w b hφ hu) (i : I) (x : L) :
    v (b.coord i x) ≤ w x := by
  by_contra! hlt
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => v (b.coord j x)) ⟨i,mem_univ i⟩
  let a := b.coord j x
  have ha : w x < v a := hlt.trans_le (hj i (mem_univ i))
  have hp := zero_le.trans_lt ha
  let c : I → v.valuationSubring := fun k =>
    ⟨b.coord k x / a,by
      change v (b.coord k x / a) ≤ 1
      rw [map_div₀]
      exact (div_le_one hp).mpr (hj _ (mem_univ _))⟩
  have hc : c j = 1 := Subtype.ext (div_self (v.pos_iff.mp hp))
  have he := h c ⟨j,hc⟩
  simp only [← map_mul,← map_sum] at he
  let z : w.valuationSubring := ∑ k, mapRing v w (algebraMap K L) hφ (c k) * ⟨b k,hu k⟩
  have hz : w (z:L) = 1 := (SmithReduction.residue_ne_zero_iff w z).mp he
  have hx : (z:L) * algebraMap K L a = x := by
    change w.valuationSubring.subtype z * algebraMap K L a = x
    unfold z
    rw [map_sum,sum_mul]
    refine Eq.trans ?_ (b.sum_repr x)
    refine sum_congr rfl fun k _ => ?_
    change algebraMap K L (b.coord k x / a) * b k * algebraMap K L a =
      b.coord k x • b k
    rw [mul_right_comm,← map_mul,div_mul_cancel₀ _ (v.pos_iff.mp hp),Algebra.smul_def]
  exact ha.ne (by rw [← hx,map_mul,hz,one_mul,hφ])

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    {Q : V → Type} [∀ x,Fintype (Q x)]

include hφ in
theorem residue_bound (B : PowerBasis K L) (hb : w B.gen ≤ 1)
    (hB : Independent v w B.basis hφ (fun i => by
      rw [B.basis_eq_pow,map_pow]
      exact pow_le_one₀ zero_le hb))
    (a : Fin (need B V E) ↪ Residue v)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    treeInf v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) +
      ∑ e, Real.log (need B V E) / p e := by
  obtain ⟨t,ht,hd⟩ := nodes v a
  exact node_bound B v w hφ hb (contractive v w hφ B.basis _ hB) t ht hd
    owner p h hp le_rfl F i hi

#print axioms residue_bound
#print axioms nodes
#print axioms contractive
end
end SmithGauge.Descent
