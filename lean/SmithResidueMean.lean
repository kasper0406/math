import SmithResidueMinor
import SmithResidueSite
import SmithIdeal

/-! A weighted majorization bound using only principal minors indexed by
strict upper sets of the original probabilities. -/
namespace SmithGauge
open Matrix Finset SmithMixed SmithCompound SmithPrefix SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {n : ℕ}

private theorem sort_flags (p : Price.Law (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), ∀ s : Finset (Fin n),
      (∀ i ∈ s, ∀ j ∉ s, p.w j < p.w i) →
      ∀ h : s.card ≤ n, s = (front h).val.map e.toEmbedding := by
  let f := fun i => OrderDual.toDual (p.w i)
  let e := Tuple.sort f
  have he : Antitone (p.w ∘ e) := Tuple.monotone_sort f
  refine ⟨e,fun s hs h => ?_⟩
  let t := (front h).val.map e.toEmbedding
  have hc : t.card = s.card := by rw [show t = _ from rfl,card_map]; exact (front h).property
  by_contra hn
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun h => hn (eq_of_subset_of_card_le h hc.le))
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (fun h => hn (eq_of_subset_of_card_le h hc.ge).symm)
  obtain ⟨his,hit⟩ := mem_sdiff.mp hi
  obtain ⟨hjt,hjs⟩ := mem_sdiff.mp hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hjt
  obtain ⟨l,rfl⟩ := e.surjective i
  have hl : s.card ≤ l.val := by
    by_contra! hlt
    exact hit (mem_map.mpr ⟨l,(mem_front h l).mpr hlt,rfl⟩)
  exact (hs _ his _ hjs).not_ge (he (Fin.le_def.mpr (((mem_front h k).mp hk).le.trans hl)))

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

/-- Match the sorted final Smith list to the prescribed order, allowing
arbitrary ties. No differentiability or density of values is needed. -/
theorem minor_mean (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (p : Price.Law (Fin n)) (g : Fin n → ℝ)
    (h : ∀ (k : ℕ) (s : Set.powersetCard (Fin n) k),
      (∀ i ∈ s.val, ∀ j ∉ s.val, p.w j < p.w i) →
      0 < v (compound k M s s) ∧
      (∑ i ∈ s.val, g i) ≤ Real.log (v (compound k M s s))) :
    ∃ d : Fin n → K, (∀ i, d i ≠ 0) ∧ p.mean g ≤ p.mean (SmithEndpoints.delta v d) ∧
      ∀ a : ℝ, power v a M = ∑ i, (v (d i) : ℝ)^a := by
  obtain ⟨d,A,B,hd,hs,hA,hB,hM⟩ := SmithReductionSort.exists_sorted v M hm
  obtain ⟨e,he⟩ := sort_flags p
  let l := SmithEndpoints.delta v (d ∘ e.symm)
  refine ⟨d ∘ e.symm,fun i => hd _,?_,fun a => ?_⟩
  · have hh (b : ℝ) : ∑ i, (if b ≤ p.w i then g i - l i else 0) ≤ 0 := by
      let S := univ.filter (fun i => b ≤ p.w i)
      let s : Set.powersetCard (Fin n) S.card := ⟨S,rfl⟩
      have ht (i) (hi : i ∈ S) (j) (hj : j ∉ S) : p.w j < p.w i :=
        lt_of_lt_of_le (lt_of_not_ge (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)))
          (mem_filter.mp hi).2
      have hn : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin _)
      obtain ⟨hp,hg⟩ := h _ s ht
      have hmax := (SmithReductionSort.prefix_max v M d A B hs hA hB hM hn).2 ⟨s,s,rfl⟩
      have hlog := Real.log_le_log (NNReal.coe_pos.mpr hp) (NNReal.coe_le_coe.mpr hmax)
      rw [SmithReduction.logProd v d hd] at hlog
      rw [← sum_filter,sum_sub_distrib,sub_nonpos]
      refine (hg.trans hlog).trans_eq ?_
      change _ = ∑ i ∈ S, l i
      conv => rhs; rw [he S ht hn, sum_map]
      simp only [l,SmithEndpoints.delta,Function.comp_apply,Equiv.toEmbedding_apply,
        Equiv.symm_apply_apply]
    let s := insert (0:ℝ) (univ.image p.w)
    have h0 : 0 ∈ s := mem_insert_self _ _
    have ht (i : Fin n) : p.w i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have hmin (i : Fin n) : min (p.w i) (s.max' ⟨0,h0⟩) = p.w i :=
      min_eq_left (le_max' s _ (ht i))
    simpa only [hmin,Price.Law.mean,mul_sub,sum_sub_distrib,sub_nonpos] using
      Flag.clipped_le (p := p) (g := fun i => g i - l i) hh s h0 (fun i _ => ht i)
  · rw [power_eq v a M d A B hA hB hM]
    exact (Equiv.sum_comp e.symm (fun i => (v (d i) : ℝ)^a)).symm

/-- The probability of a Smith label is proportional to the positive
power of its absolute value. -/
def Gibbs (a : ℝ) (d : Fin n → K) (p : Price.Law (Fin n)) : Prop :=
  ∀ i, p.w i = (v (d i) : ℝ)^a / (∑ j, (v (d j) : ℝ)^a)

theorem gibbs_support (a : ℝ) (ha : 0 < a) (d f : Fin n → K)
    (hd : ∀ i, d i ≠ 0) (hf : ∀ i, f i ≠ 0)
    (p : Price.Law (Fin n)) (hp : Gibbs v a d p) :
    p.mean (SmithEndpoints.delta v f) - p.mean (SmithEndpoints.delta v d) ≤
      Real.log (∑ i, (v (f i) : ℝ)^a) / a - Real.log (∑ i, (v (d i) : ℝ)^a) / a := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    have e := p.total
    simp at e
  let l (g : Fin n → K) (i : ℕ) := if h : i < n then Real.log (v (g ⟨i,h⟩)) else 0
  have he (g : Fin n → K) (hg : ∀ i, g i ≠ 0) :
      ∑ i ∈ range n, Real.exp (a*l g i) = ∑ i, (v (g i) : ℝ)^a := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    unfold l
    rw [dite_eq_left i.isLt,Real.rpow_def_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hg i))),mul_comm]
  have h := SmithTangent.supporting hn ha (l d) (l f)
  rw [he d hd,he f hf,Finset.sum_range] at h
  refine le_trans (le_of_eq ?_) h
  rw [Price.Law.mean,Price.Law.mean,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,SmithVariation.weight,ite_eq_left i.isLt,he d hd,hp i]
  simp only [l,dite_eq_left i.isLt]
  rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))),mul_comm
    (Real.log _)]
  rfl

end
end SmithGauge
