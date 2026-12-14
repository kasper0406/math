import SmithOverlapSharp

/-! Equality with the weighted rank bound is equivalent to nonsplitting
of the residue parameter. This detects a strict extension drop. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem central_passive (s : Residue v)
    (h : Balanced v (tables s none) (fun _ => uniform D)) :
    SmithMixed.Flag.Passive (fun _ : Unit => form)
      (fun _ => SmithMixed.Flag.Inseparable.coeff s) (fun _ => uniform D) := by
  intro M hm z b hb
  let G (i : L) : Gauge (Residue v) 2 :=
    ⟨M i, (M i)⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm i)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hm i))⟩
  let U := fun h => G (middle.symm h)
  let w := fun h => z (middle.symm h)
  have he : (∑ i, (uniform D).mean (fun j => -w i j)) ≤ -b := by
    refine h U (fun i => ⟨hm _,fun _ _ _ => le_rfl⟩) _ _ ?_
    intro x hx
    let y := fun l => x.2 (middle l)
    have ht := central_act s U y
    have hu : (fun h => y (middle.symm h)) = x.2 := by
      funext i
      obtain ⟨j,rfl⟩ := middle.surjective i
      rfl
    rw [hu] at ht
    have hh : SmithMixed.act form (SmithMixed.Flag.Inseparable.coeff s) M y ≠ 0 :=
      ht.symm.trans_ne hx
    rw [sum_neg_distrib,neg_le_neg_iff,← Equiv.sum_comp middle]
    exact hb () y hh
  rw [neg_mean,neg_le_neg_iff,← Equiv.sum_comp middle] at he
  exact he

variable (s : v.valuationSubring) (a : L → ℝ)

theorem log_cost (e : L) :
    logCost v (a e) (edges K e) = Real.log 2 / a e := by
  change logCost v (a e) (diagonal (ones K e)) = _
  rw [logCost,SmithReductionSpectrum.power_presented v _ _ _
    (SmithIdeal.diagonal_presents v (ones K e))]
  simp [ones,D]

theorem start_value :
    cost v own dim a (tables (s : K)) (edges K) 1 = ∑ i, Real.log 2 / a i := by
  have he (x : V) : vertex v (move own dim (tables (s : K)) 1 x) = 0 := by
    rw [← cast v s]
    change vertex v (act (fun _ => 1) (castTable v (tables s x))) = 0
    rw [act_one,unit_vertex v _ (unit v s x)]
  simp [cost,he,pair,log_cost v a]

theorem bound (ha : ∀ i, 0 < a i) :
    treeInf v own a (funVal (s : K)) ≤ ∑ i, Real.log 2 / a i := by
  rw [← value (s : K),treeInf,FullCuts.all_inf v own dim a _ _ (cuts _) ha _ (eval_ne _),
    ← start_value v s a]
  exact (orbitInf_bounds v own dim a _ _ ha _ (eval_ne _) 1).2

variable [CharP (Residue v) 2]

theorem single_iff (hv : DenseLengths v) (ha : ∀ i, 0 < a i) :
    treeInf v own a (funVal (s : K)) = ∑ i, Real.log 2 / a i ↔
      ∀ t : Residue v, t^2 ≠ residue v s := by
  refine ⟨fun h => ?_,fun hs => single_inf v s hs a ha⟩
  rw [← value (s : K),treeInf,FullCuts.all_inf v own dim a _ _ (cuts _) ha _ (eval_ne _),
    ← start_value v s a] at h
  have hm (G : Moves K dim) : cost v own dim a (ambient v own dim (tables s)) (edges K) 1 ≤
      cost v own dim a (ambient v own dim (tables s)) (edges K) G := by
    rw [cast,← h]
    exact (orbitInf_bounds v own dim a _ _ ha _ (eval_ne _) G).2
  have hg (i) : Gibbs v (a i) (ones K i) (law i) := by
    intro j
    simp [ones,law,uniform,D]
  have hc := (certified_iff v own dim a (tables s) (ones K) law hv
    (fun e => by simp [own]) ha (fun _ _ => one_ne_zero) (unit v s) hg).mpr hm
  have hh := hc.balance none
  rw [reduce] at hh
  exact (SmithMixed.Flag.Inseparable.single_iff _).mp (central_passive v _ hh)

#print axioms single_iff
end
end SmithGauge.InseparableStar
