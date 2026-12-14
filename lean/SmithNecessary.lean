import SmithNecessaryEdge

/-! Necessity of residue balance at a single normalized vertex over a
valued field realizing every real log length. -/
namespace SmithGauge
open Matrix Finset SmithMixed SmithChart SmithVariation
open scoped NNReal
noncomputable section

variable {K L P : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype P]
    {r : L → ℕ} (v : Valuation K ℝ≥0)
    (T : Slot P r → v.valuationSubring) (a : L → ℝ)
    (d : ∀ l, Fin (r l) → K) (p : ∀ l, Price.Law (Fin (r l)))

/-- Given any lifted basis and a linear test on the slots, the right
derivative is realized by one of the slots surviving reduction. -/
theorem active_slope (U : ∀ l, Gauge v.valuationSubring (r l))
    (ht : ∃ x, v (T x : K) = 1) (c : Slot P r → ℝ) :
    let S := act (fun l => iso v (U l)) (castTable v T)
    ∃ x, act (fun l => red v (U l)) (residueTable v T) x ≠ 0 ∧
      site v S c 0 = 0 ∧ HasDerivWithinAt (site v S c) (c x) (Set.Ici 0) 0 := by
  classical
  intro S
  have hn : ∃ x, residueTable v T x ≠ 0 := by
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,(SmithReduction.residue_ne_zero_iff v (T x)).mpr hx⟩
  let J := univ.filter (fun x => v (S x) = 1)
  obtain ⟨i,hi⟩ := act_nonzero (fun l => red v (U l)) hn
  have hui : v (S i) = 1 := (reduction_act v T U i).mp hi
  obtain ⟨x,hx,hb⟩ := exists_max_image J c ⟨i,mem_filter.mpr ⟨mem_univ _,hui⟩⟩
  have hv := (mem_filter.mp hx).2
  have hs : ∀ i (_ : Unit), v (S i) ≤ 1 :=
    fun i _ => act_bound v U (castTable v T) (fun j => (T j).property) i
  have hg : IsGreatest {b | ∃ i, ∃ _ : Unit, v (S i) = 1 ∧ c i = b} (c x) := by
    refine ⟨⟨x,(),hv,rfl⟩,?_⟩
    rintro b ⟨j,_,hj,rfl⟩
    exact hb j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨x,(reduction_act v T U x).mpr hv,?_,rightSlope _ _ zero_lt_one hs hg⟩
  have h0 := (existsSlope (fun j (_ : Unit) => v (S j)) (fun j _ => c j)
      zero_lt_one hs ⟨i,(),hui⟩).1
  simpa only [site,NNReal.coe_one,Real.log_one] using h0

omit [Fintype P] in
/-- Arbitrary directions can be realized separately at every time. No
continuity assumption on the choice of representatives is needed. -/
theorem path_min (hv : AllLengths v) (hm : LocalMin v T a d)
    (U W : ∀ l, Gauge v.valuationSubring (r l))
    (hw : ∀ l, diagonal (d l) * (iso v (U l)).inv =
      (iso v (W l)).inv * diagonal (d l))
    (z : ∀ l, Fin (r l) → ℝ) (t : ℝ) :
    (∑ l, logCost v (a l) (diagonal (d l))) ≤
      site v (act (fun l => iso v (U l)) (castTable v T))
        (fun x => ∑ l, z l (x.2 l)) t +
      ∑ l, tilt v (a l) (d l) (z l) t := by
  choose c hc using fun l i => hv (t * z l i)
  have he (l) := tilt_eq v (a l) (d l) (z l) (U l) (W l) (hw l) t (c l) (hc l)
  have h := hm (fun l => scale (c l) * iso v (U l))
  rw [act_mul,vertex_scale] at h
  have hd (x : Slot P r) : motion v c x = t * ∑ l, z l (x.2 l) := by
    unfold motion coeff
    rw [mul_sum]
    exact sum_congr rfl fun l _ => hc l _
  simpa only [he,site,logMax,hd,one_mul] using h

/-- The probability flags at one locally minimizing normalized vertex
must pass every adapted residue support test. -/
theorem necessary (hv : AllLengths v) (ha : ∀ l, 0 < a l)
    (hd : ∀ l i, d l i ≠ 0) (ht : ∃ x, v (T x : K) = 1)
    (hp : ∀ l, Gibbs v (a l) (d l) (p l)) (hm : LocalMin v T a d) :
    Balanced v (residueTable v T) p := by
  intro M hM z b hb
  choose U W hu hw using fun l =>
    lift_adapted v (ha l) (hd l) (hp l) (M l) (hM l)
  let c (x : Slot P r) := ∑ l, z l (x.2 l)
  obtain ⟨x,hx,h0,hsite⟩ := active_slope v T U ht c
  simp only [hu] at hx
  have he (l) (_ : l ∈ univ) :
      HasDerivWithinAt (tilt v (a l) (d l) (z l)) (-((p l).mean (z l))) (Set.Ici 0) 0 :=
    (tilt_derivative v (ha l) (hd l) (hp l) (z l)).hasDerivWithinAt
  have hmin := minSlope (hsite.add (HasDerivWithinAt.fun_sum he)) (by
    intro t _
    simp only [Pi.add_apply, h0, zero_add, tilt_zero]
    exact path_min v T a d hv hm U W hw z t)
  rw [sum_neg_distrib] at hmin
  exact le_trans (by linarith only [hmin] : (∑ l, (p l).mean (z l)) ≤ c x) (hb x hx)

#print axioms active_slope
#print axioms path_min
#print axioms necessary
end
end SmithGauge
