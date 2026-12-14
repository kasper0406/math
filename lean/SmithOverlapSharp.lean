import SmithOverlapCertificate
import SmithOverlapShear

/-! Sharpness of the uniform-in-the-residue-field overlap bound.
The price here is the ground-field infimum over all tree presentations. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (a : L → ℝ) (ha : ∀ i, 0 < a i)

theorem eval_ne (s : K) :
    evaluate own dim (tables s) (edges K) (plane 1) ≠ 0 := by
  rw [value]
  exact nz s

include hs ha in
theorem single_inf :
    treeInf v own a (funVal (s : K)) = ∑ i, Real.log 2 / a i := by
  rw [← value (s : K),treeInf,FullCuts.all_inf v own dim a _ _ (cuts _) ha _ (eval_ne _),
    ← cast v s]
  rw [certified_inf v _ _ _ _ _ _ (certified v s hs a ha)]
  refine sum_congr rfl fun i _ => ?_
  rw [logCost,SmithReductionSpectrum.power_presented v _ _ _
    (SmithIdeal.diagonal_presents v (ones K i))]
  simp [ones,D]

variable [CharP (Residue v) 2]

include hs ha in
theorem strict_inf (hv : DenseLengths v) :
    treeInf v own a (physicalProduct (funVal (s : K)) (funVal (s : K))) <
      treeInf v own a (funVal (s : K)) + treeInf v own a (funVal (s : K)) := by
  have hp := prepared v s hs a ha
  have hm := minimum v s hs a ha
  have hi := eval_ne (s : K)
  have he := hp.add_iff hp hv (fun e => by simp [own]) ha _ _ hi hi hm hm
  have hb : ¬ProductTest v (tables s) (tables s) law law := by
    intro h
    have hh := h none
    rw [reduce] at hh
    exact fails v _ hh
  have hx := cuts (s : K)
  have hj := (TreeIncidence.common own dim _ _ dim _ _ tree hx hx).full own dim _ _ dim _ _
  have hn := (evaluate_join own dim dim _ _ _ _ _ _).trans_ne (mul_ne_zero hi hi)
  rw [← value (s : K),← evaluate_physical own dim _ _ dim _ _,treeInf,treeInf,
    FullCuts.all_inf v own _ a _ _ hj.2.2 ha _ hn,
    FullCuts.all_inf v own _ a _ _ hx ha _ hi]
  exact lt_of_le_of_ne (orbitInf_join_le v own dim dim a _ _ _ _ ha _ _ hi hi) (he.not.mpr hb)

variable (w : L → ℝ) (l : ℝ) (hw : ∀ e, 0 < w e) (hl : 0 < l)

include hs hw hl in
theorem strict_price (hv : DenseLengths v) :
    treePrice v own (physicalProduct (funVal (s : K)) (funVal (s : K))) w l <
      treePrice v own (funVal (s : K)) w l + treePrice v own (funVal (s : K)) w l := by
  have hn : funVal (s : K) ≠ 0 := fun h => nz _ (congrFun h (plane 1))
  have hh : physicalProduct (funVal (s : K)) (funVal (s : K)) ≠ 0 := fun h =>
    mul_ne_zero (nz _) (nz _) (congrFun h (fun x => (plane 1 x,plane 1 x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,treePrice_nonzero _ _ _ _ _ hn,← WithBot.coe_add,
    WithBot.coe_lt_coe,← mul_add]
  exact mul_lt_mul_of_pos_left (strict_inf v s hs _ (fun e => div_pos hl (hw e)) hv) hl

include hw hl in
theorem counterexample (hv : DenseLengths v) (hk : ¬PerfectField (Residue v)) :
    ∃ F : (V → D) → K, F ≠ 0 ∧
      treePrice v own (physicalProduct F F) w l < treePrice v own F w l + treePrice v own F w l := by
  have h : ∃ c : Residue v, ∀ t : Residue v, t^2 ≠ c := by
    by_contra! h
    have : PerfectRing (Residue v) 2 := PerfectRing.ofSurjective _ 2 h
    exact hk (PerfectRing.toPerfectField _ 2)
  obtain ⟨c,hc⟩ := h
  obtain ⟨u,rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨funVal (u : K),fun h => nz _ (congrFun h (plane 1)),strict_price v u hc w l hw hl hv⟩

#print axioms single_inf
#print axioms strict_inf
#print axioms strict_price
#print axioms counterexample
end
end SmithGauge.InseparableStar
