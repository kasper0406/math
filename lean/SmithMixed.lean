import Price
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
A sufficient condition for balance after mixed changes of basis over the residue field.
The input is a scalar coefficient table with arbitrary finite leg dimensions. No
algebraic closure or characteristic restriction on the field is needed.
-/

namespace SmithMixed
open Price Finset
noncomputable section

variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]

/-- Row operations permitted by an increasing probability flag.
Equal probability blocks need not be diagonal or triangular. -/
def Adapted (p : Law I) (M : Matrix I I K) : Prop :=
  M.det ≠ 0 ∧ ∀ i j, M i j ≠ 0 → p.w i ≤ p.w j

/-- A nonzero permutation term of the determinant matches equal probabilities. -/
theorem pivots {p : Law I} {M : Matrix I I K} (h : Adapted p M) :
    ∃ σ : Equiv.Perm I, (∀ j, M (σ j) j ≠ 0) ∧ (∀ j, p.w (σ j) = p.w j) := by
  obtain ⟨hd,hM⟩ := h
  have hex : ∃ σ : Equiv.Perm I, ∀ j, M (σ j) j ≠ 0 := by
    by_contra! h
    apply hd
    rw [Matrix.det_apply]
    apply sum_eq_zero
    intro σ _
    obtain ⟨j,hj⟩ := h σ
    rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj, smul_zero]
  obtain ⟨σ,hσ⟩ := hex
  refine ⟨σ,hσ, fun j => ?_⟩
  have hle : ∀ i, p.w (σ i) ≤ p.w i := fun i => hM _ _ (hσ i)
  by_contra hn
  have hlt : ∑ i, p.w (σ i) < ∑ i, p.w i :=
    sum_lt_sum (fun i _ => hle i) ⟨j,mem_univ j,(hle j).lt_of_ne hn⟩
  exact hlt.ne (Equiv.sum_comp σ p.w)

omit [DecidableEq I] in
theorem law_perm (p : Law I) (σ : Equiv.Perm I) (h : ∀ i, p.w (σ i) = p.w i) :
    p.map σ = p := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map]
  simpa only [Law.mean,h] using (Equiv.sum_comp σ (fun i => p.w i * g i))


variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
  {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]

/-- Only the coordinate maps of the chart enter the residue calculation.
The input coefficient list describes the full nonzero support. -/
def act (t : Chart E A) (c : E → K) (M : ∀ l, Matrix (A l) (A l) K)
    (x : ∀ l, A l) : K :=
  ∑ e, c e * ∏ l, M l (x l) (t.ix l e)

/-- Each charged tuple must be maximal and unique at its vector of marginal
levels, among all supported tuples. This condition is checked in the input
basis alone. -/
def Separated (t : Chart E A) (p : ∀ l, Law (A l)) (q : Law E) : Prop :=
  ∀ e, 0 < q.w e → ∀ f, (∀ l, (p l).w (t.ix l e) ≤ (p l).w (t.ix l f)) → f = e

variable [∀ l, DecidableEq (A l)]

/-- No cancellation at a charged pivot tuple, even if the matrices mix tied
levels. -/
theorem survives {t : Chart E A} {p : ∀ l, Law (A l)} {q : Law E}
    (hs : Separated t p q) {c : E → K} (hc : ∀ e, 0 < q.w e → c e ≠ 0)
    {M : ∀ l, Matrix (A l) (A l) K} (hM : ∀ l, Adapted (p l) (M l))
    (σ : ∀ l, Equiv.Perm (A l)) (hn : ∀ l j, M l (σ l j) j ≠ 0)
    (hp : ∀ l j, (p l).w (σ l j) = (p l).w j) (e : E) (he : 0 < q.w e) :
    act t c M (fun l => σ l (t.ix l e)) ≠ 0 := by
  classical
  unfold act
  rw [sum_eq_single e]
  · exact mul_ne_zero (hc e he) (prod_ne_zero_iff.mpr (fun l _ => hn l _))
  · intro f _ hfe
    have hex : ∃ l, M l (σ l (t.ix l e)) (t.ix l f) = 0 := by
      by_contra! h
      apply hfe
      apply hs e he f
      intro l
      rw [← hp l]
      exact (hM l).2 _ _ (h l)
    obtain ⟨l,hl⟩ := hex
    rw [prod_eq_zero (f := fun j => M j (σ j (t.ix j e)) (t.ix j f)) (mem_univ l) hl, mul_zero]
  · simp

variable [DecidableEq L]

/-- A law on the actual transformed tensor, allowing zero mass on extra entries. -/
def Carries (T : (∀ l, A l) → K) (p : ∀ l, Law (A l)) : Prop :=
  ∃ r : Law (∀ l, A l), (∀ l, r.map (fun x => x l) = p l) ∧
    ∀ x, 0 < r.w x → T x ≠ 0

/-- Balance from a separated input support law. -/
theorem transfer {t : Chart E A} {p : ∀ l, Law (A l)} {q : Law E}
    (hm : ∀ l, q.map (t.ix l) = p l)
    (hs : Separated t p q) {c : E → K} (hc : ∀ e, 0 < q.w e → c e ≠ 0)
    {M : ∀ l, Matrix (A l) (A l) K} (hM : ∀ l, Adapted (p l) (M l)) :
    Carries (act t c M) p := by
  choose σ hn hp using fun l => pivots (hM l)
  let f : E → (∀ l, A l) := fun e l => σ l (t.ix l e)
  refine ⟨q.map f, fun l => ?_, fun x hx => ?_⟩
  · rw [Law.map_map]
    change q.map (fun e => σ l (t.ix l e)) = _
    rw [← Law.map_map, hm]
    exact law_perm _ _ (hp l)
  · classical
    have hex : ∃ e, f e = x ∧ 0 < q.w e := by
      by_contra! ha
      apply hx.not_ge
      unfold Law.map
      refine sum_nonpos fun e _ => ?_
      split
      · next h => exact ha e h
      · exact le_rfl
    obtain ⟨e,rfl,he⟩ := hex
    exact survives hs hc hM σ hn hp e he


variable [∀ l, DecidableEq (B l)]

/-- A residue-field filtered product result. Neither the basis changes nor
the rows of their pivots need to factor across the paired coordinates. -/
theorem mixed_product {t : Chart E A} {s : Chart F B}
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {q : Law E} {u : Law F}
    (ht : ∀ l, q.map (t.ix l) = p l) (hu : ∀ l, u.map (s.ix l) = r l)
    (hs : Separated (t.prod s) (fun l => (p l).prod (r l)) (q.prod u))
    {c : E → K} {d : F → K} (hc : ∀ e, c e ≠ 0) (hd : ∀ f, d f ≠ 0)
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}
    (hM : ∀ l, Adapted ((p l).prod (r l)) (M l)) :
    Carries (act (t.prod s) (fun x => c x.1 * d x.2) M)
      (fun l => (p l).prod (r l)) := by
  apply transfer _ hs (fun x _ => mul_ne_zero (hc x.1) (hd x.2)) hM
  intro l
  simp only [Chart.prod, Law.map_prod, ht, hu]

omit [∀ l, DecidableEq (A l)] in
/-- Every testing filtration in the given coordinates is bounded by the
prescribed weighted means. -/
theorem Carries.test {T : (∀ l, A l) → K} {p : ∀ l, Law (A l)}
    (h : Carries T p) (z : ∀ l, A l → ℝ) (b : ℝ)
    (hb : ∀ x, T x ≠ 0 → b ≤ ∑ l, z l (x l)) :
    b ≤ ∑ l, (p l).mean (z l) := by
  obtain ⟨r, hr, hn⟩ := h
  calc
    b = r.mean (fun _ => b) := (r.mean_const b).symm
    _ ≤ r.mean (fun x => ∑ l, z l (x l)) := r.mean_mono (fun x hx => hb x (hn x hx))
    _ = ∑ l, r.mean (fun x => z l (x l)) := by
      unfold Law.mean
      simp only [mul_sum]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [← hr l, Law.mean_map]



/-- The expected tightness condition on one input table. It compares all
support points against each charged point, with the same leg weights on
the two tables. -/
def Top (t : Chart E A) (p : ∀ l, Law (A l)) (q : Law E) (a : L → ℝ) : Prop :=
  ∀ e, 0 < q.w e → ∀ f, (∑ l, a l * Real.log ((p l).w (t.ix l f))) ≤
    ∑ l, a l * Real.log ((p l).w (t.ix l e))

omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)] in
/-- Tightness of the charged rows in the two individual tables implies
maximality after grouping. Equal-level collisions across entire tuples
still have to be excluded, though individual legs may have ties. -/
theorem separated_of_top {t : Chart E A} {s : Chart F B}
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {q : Law E} {u : Law F}
    {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : Top t p q a) (hu : Top s r u a)
    (hinj : Function.Injective (fun x : E × F => fun l =>
      (p l).w (t.ix l x.1) * (r l).w (s.ix l x.2))) :
    Separated (t.prod s) (fun l => (p l).prod (r l)) (q.prod u) := by
  intro x hx y hle
  have hx₁ : 0 < q.w x.1 := pos_of_mul_pos_left hx (u.nn x.2)
  have hx₂ : 0 < u.w x.2 := pos_of_mul_pos_right hx (q.nn x.1)
  let w (e : E × F) (l : L) := (p l).w (t.ix l e.1) * (r l).w (s.ix l e.2)
  change ∀ l, w x l ≤ w y l at hle
  have hw (e : E × F) (l : L) : 0 < w e l := mul_pos (hp l _) (hr l _)
  have he (e : E × F) : (∑ l, a l * Real.log (w e l)) =
      (∑ l, a l * Real.log ((p l).w (t.ix l e.1))) +
      ∑ l, a l * Real.log ((r l).w (s.ix l e.2)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [show w e l = _ from rfl, Real.log_mul (hp l (t.ix l e.1)).ne'
      (hr l (s.ix l e.2)).ne', mul_add]
  have hb : (∑ l, a l * Real.log (w y l)) ≤ ∑ l, a l * Real.log (w x l) := by
    rw [he, he]
    exact add_le_add (ht x.1 hx₁ y.1) (hu x.2 hx₂ y.2)
  apply hinj
  change w y = w x
  funext l
  apply Eq.symm
  by_contra hne
  apply hb.not_gt
  refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (hw x j) (hle j)) (ha j).le) ?_
  exact ⟨l,mem_univ _,mul_lt_mul_of_pos_left
    (Real.log_lt_log (hw x l) ((hle l).lt_of_ne hne)) (ha l)⟩


open Real

variable [∀ l, Nonempty (A l)] [∀ l, Nonempty (B l)]

omit [Fintype L] [DecidableEq L] [∀ l, DecidableEq (A l)] in
/-- Gibbs inequality on a single leg, with arbitrary competing potentials. -/
theorem leg_bound {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (x : ∀ l, A l → ℝ) (l : L) (p : Law (A l)) :
    a l * p.H ≤ p.mean (x l) + a l * log (Chart.Z a x l) := by
  have hg := p.gibbs (Chart.soft a x l) (fun _ _ =>
    div_pos (exp_pos _) (Chart.Z_pos _ _ _))
  refine (mul_le_mul_of_nonneg_left hg (ha l).le).trans_eq ?_
  conv_rhs => rhs; rw [← p.mean_const (a l * log (Chart.Z a x l))]
  rw [← Law.mean_add]
  unfold Law.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm]
  congr 1
  simp only [Chart.soft, log_div (exp_pos _).ne' (Chart.Z_pos _ _ _).ne', log_exp]
  rw [neg_sub, mul_sub, mul_div_cancel₀ _ (ha l).ne']
  ring

omit [∀ l, DecidableEq (A l)] in
/-- The lower bound with arbitrary potentials on the transformed support. -/
theorem Carries.dual {T : (∀ l, A l) → K} {p : ∀ l, Law (A l)}
    (h : Carries T p) {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (x : ∀ l, A l → ℝ) (b : ℝ)
    (hb : ∀ u, T u ≠ 0 → ∑ l, x l (u l) ≤ b) :
    ∑ l, a l * (p l).H ≤ b + Chart.penalty a x := by
  have hw := h.test (fun l i => -x l i) (-b) (fun u hu => by
    rw [sum_neg_distrib]
    exact neg_le_neg (hb u hu))
  have he (l : L) : (p l).mean (fun i => -x l i) = -(p l).mean (x l) := by
    simp [Law.mean, mul_neg]
  simp only [he, sum_neg_distrib, neg_le_neg_iff] at hw
  refine (sum_le_sum (fun l _ => leg_bound ha x l (p l))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hw le_rfl

/-- After a possibly non-product adapted change of basis, even non-additive
potentials on pairs cannot undercut the sum of input marginal entropies. -/
theorem mixed_dual {t : Chart E A} {s : Chart F B}
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {q : Law E} {u : Law F}
    (ht : ∀ l, q.map (t.ix l) = p l) (hu : ∀ l, u.map (s.ix l) = r l)
    (hs : Separated (t.prod s) (fun l => (p l).prod (r l)) (q.prod u))
    {c : E → K} {d : F → K} (hc : ∀ e, c e ≠ 0) (hd : ∀ f, d f ≠ 0)
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}
    (hM : ∀ l, Adapted ((p l).prod (r l)) (M l))
    {a : L → ℝ} (ha : ∀ l, 0 < a l) (x : ∀ l, A l × B l → ℝ) (b : ℝ)
    (hb : ∀ v, act (t.prod s) (fun j => c j.1 * d j.2) M v ≠ 0 →
      ∑ l, x l (v l) ≤ b) :
    (∑ l, a l * (p l).H) + (∑ l, a l * (r l).H) ≤ b + Chart.penalty a x := by
  simpa only [Law.prod_H, mul_add, sum_add_distrib] using
    (mixed_product ht hu hs hc hd hM).dual ha x b hb

#print axioms pivots
#print axioms survives
#print axioms transfer
#print axioms mixed_product
#print axioms Carries.test
#print axioms separated_of_top
#print axioms Carries.dual
#print axioms mixed_dual

end
end SmithMixed
