import SmithNecessaryLengths

/-! Dense log lengths suffice for the necessity of the residue test.
Only the values of the site and edge functions have to be continuous. -/
namespace SmithGauge
open Matrix Finset SmithChart SmithVariation
open scoped NNReal
noncomputable section

variable {K L P : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype P]
    {r : L → ℕ} (v : Valuation K ℝ≥0)
    (T : Slot P r → v.valuationSubring) (a : L → ℝ)
    (d : ∀ l, Fin (r l) → K) (p : ∀ l, Price.Law (Fin (r l)))

omit [DecidableEq L] in
theorem continuous_site_lengths (S : Slot P r → K) :
    Continuous (fun z : ∀ l, Fin (r l) → ℝ =>
      site v S (fun x => ∑ l, z l (x.2 l)) 1) := by
  classical
  let J := univ.filter (fun x => 0 < v (S x))
  let f (x : Slot P r) (z : ∀ l, Fin (r l) → ℝ) :=
    Real.log (v (S x)) + ∑ l, z l (x.2 l)
  have he (z : ∀ l, Fin (r l) → ℝ) :
      site v S (fun x => ∑ l, z l (x.2 l)) 1 =
        sSup ((fun x => f x z) '' (J : Set (Slot P r))) := by
    unfold site logMax
    apply congrArg sSup
    ext y
    simp [J,f]
  rw [funext he]
  rcases J.eq_empty_or_nonempty with h|h
  · simp [h]
    exact continuous_const
  · simp_rw [← Finset.sup'_eq_csSup_image J h]
    refine Continuous.finset_sup'_apply (f := f) h fun x _ =>
      continuous_const.add (continuous_finsetSum _ fun l _ => ?_)
    exact (continuous_apply _).comp (continuous_apply _)

omit [DecidableEq L] in
theorem continuous_incident (hd : ∀ l i, d l i ≠ 0) (hn : ∀ l, Nonempty (Fin (r l))) :
    Continuous (fun z : ∀ l, Fin (r l) → ℝ => ∑ l, tilt v (a l) (d l) (z l) 1) := by
  refine continuous_finsetSum _ fun l _ => ?_
  unfold tilt
  refine Continuous.div_const (Continuous.log ?_ ?_) _
  · refine continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul ?_)))
    exact (continuous_apply _).comp (continuous_apply _)
  · intro z
    have := hn l
    exact (sum_pos (fun i _ =>
      mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd l i))) _)
        (Real.exp_pos _)) univ_nonempty).ne'

/-- The diagonal path through any lifted adapted change is minimizing
at zero even when its intermediate real lengths are not all realized. -/
theorem path_min_dense (hv : DenseLengths v) (hd : ∀ l i, d l i ≠ 0)
    (hn : ∀ l, Nonempty (Fin (r l))) (hm : LocalMin v T a d)
    (U W : ∀ l, Gauge v.valuationSubring (r l))
    (hw : ∀ l, diagonal (d l) * (iso v (U l)).inv =
      (iso v (W l)).inv * diagonal (d l))
    (z : ∀ l, Fin (r l) → ℝ) (t : ℝ) :
    (∑ l, logCost v (a l) (diagonal (d l))) ≤
      site v (act (fun l => iso v (U l)) (castTable v T))
        (fun x => ∑ l, z l (x.2 l)) t +
      ∑ l, tilt v (a l) (d l) (z l) t := by
  let S := act (fun l => iso v (U l)) (castTable v T)
  let F (u : ∀ l, Fin (r l) → ℝ) :=
    site v S (fun x => ∑ l, u l (x.2 l)) 1 + ∑ l, tilt v (a l) (d l) (u l) 1
  let B := ∑ l, logCost v (a l) (diagonal (d l))
  have hc : Continuous F :=
    (continuous_site_lengths v S).add (continuous_incident v a d hd hn)
  have hf (u) : B ≤ F u := by
    refine (dense_simultaneous v r hv).induction_on (p := fun u => B ≤ F u) u
      (isClosed_le continuous_const hc) ?_
    intro c
    have h := hm (fun l => scale (c l) * iso v (U l))
    rw [act_mul,vertex_scale] at h
    have he (l) := tilt_eq v (a l) (d l) (fun i => Real.log (v (c l i : K)))
      (U l) (W l) (hw l) 1 (c l) (by intro i; rw [one_mul])
    simp only [he] at h
    exact h
  have he (l) (i : Fin (r l)) :
      -(a l) * (t * z l i) = t * (-(a l) * z l i) := by ring
  simpa only [B,F,S,site,logMax,tilt,one_mul,← mul_sum,he] using
    hf (fun l i => t * z l i)

/-- The necessity criterion over a dense log-value group, including
nontrivially valued algebraically closed fields. -/
theorem necessary_dense (hv : DenseLengths v) (ha : ∀ l, 0 < a l)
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
    exact path_min_dense v T a d hv hd (fun l => ⟨x.2 l⟩) hm U W hw z t)
  rw [sum_neg_distrib] at hmin
  exact le_trans (by linarith only [hmin] : (∑ l, (p l).mean (z l)) ≤ c x) (hb x hx)

#print axioms continuous_site_lengths
#print axioms continuous_incident
#print axioms path_min_dense
#print axioms necessary_dense
end
end SmithGauge
