import SmithPrepare
import SmithCertifiedAdd

/-! A residue criterion at every point of the orbit of a fixed presentation.
The preparation retains the original point's cost. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (a : E → ℝ)
    {P : V → Type} [∀ x, Fintype (P x)]
    (T : Tables K owner r P) (M : Bonds K r)

structure Prepared (G : Moves K r) (S : Tables v.valuationSubring owner r P)
    (d : ∀ e, Fin (r e) → K) (p : ∀ e, Price.Law (Fin (r e))) : Prop where
  perfect : ∀ e i, d e i ≠ 0
  unit : ∀ x, ∃ i, v (S x i : K) = 1
  law : ∀ e, Gibbs v (a e) (d e) (p e)
  data : ∃ (H : Moves K r) (c : V → K), (∀ x, c x ≠ 0) ∧
    moveBonds r M H = diagBonds r d ∧
    move owner r T H = (fun x i => c x * ambient v owner r S x i) ∧
    cost v owner r a T M H = cost v owner r a T M G

theorem prepared_exists (ht : ∀ x, ∃ i, T x i ≠ 0) (hm : ∀ e, (M e).det ≠ 0)
    (hr : ∀ e, 0 < r e) (G : Moves K r) :
    ∃ S d p, Prepared v owner r a T M G S d p := by
  obtain ⟨H,S,d,p,c,hd,hs,hp,hc,hH,hT,he⟩ :=
    prepare v owner r a (move owner r T G) (moveBonds r M G)
      (fun x => act_nonzero _ (ht x)) (fun e => pair_det (hm e) _ _) hr
  refine ⟨S,d,p,hd,hs,hp,H*G,c,hc,?_,?_,?_⟩
  · funext e
    simpa only [moveBonds,Pi.mul_apply,pair_mul] using congrFun hH e
  · funext x
    simpa only [move,Pi.mul_apply,act_mul] using congrFun hT x
  · rwa [cost_mul,cost_mul,one_mul] at he

variable {v owner r a T M}
theorem prepared_min {H : Moves K r} {S : Tables v.valuationSubring owner r P}
    {d : ∀ e, Fin (r e) → K} {c : V → K}
    (ht : ∀ x, ∃ i, v (S x i : K) = 1) (hc : ∀ x, c x ≠ 0)
    (hm : moveBonds r M H = diagBonds r d)
    (hs : move owner r T H = fun x i => c x * ambient v owner r S x i) :
    (∀ L, cost v owner r a T M H ≤ cost v owner r a T M L) ↔
    (∀ L, cost v owner r a (ambient v owner r S) (diagBonds r d) 1 ≤
      cost v owner r a (ambient v owner r S) (diagBonds r d) L) := by
  have he (L) :
      cost v owner r a (move owner r T H) (moveBonds r M H) L =
      (∑ x, Real.log (v (c x))) + cost v owner r a (ambient v owner r S) (diagBonds r d) L := by
    rw [hm,hs,cost,cost,← add_assoc,← sum_add_distrib]
    refine congrArg (· + _) (sum_congr rfl fun x _ => ?_)
    have hx : ∃ i, ambient v owner r S x i ≠ 0 := by
      obtain ⟨i,hi⟩ := ht x
      exact ⟨i,v.ne_zero_iff.mp (by change v (S x i : K) ≠ 0;rw [hi];exact one_ne_zero)⟩
    exact scalar_vertex v _ hx _ (hc x) (fun i : Ends owner x => L i.val)
  rw [optimal_move]
  simp only [he,add_le_add_iff_left]

/-- Every preparation of the same point gives the same answer. -/
theorem Prepared.iff {G : Moves K r} {S : Tables v.valuationSubring owner r P}
    {d : ∀ e, Fin (r e) → K} {p : ∀ e, Price.Law (Fin (r e))}
    (h : Prepared v owner r a T M G S d p)
    (hv : DenseLengths v) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (ha : ∀ e, 0 < a e) :
    Certified v owner r a S d p ↔ ∀ L, cost v owner r a T M G ≤ cost v owner r a T M L := by
  obtain ⟨H,c,hc,hm,hs,he⟩ := h.data
  rw [certified_iff v owner r a S d p hv hne ha h.perfect h.unit h.law,
    ← prepared_min h.unit hc hm hs,he]

/-- The value at a certified point equals the infimum. This direction
has no density or loop-free hypothesis. -/
theorem Prepared.value {G : Moves K r} {S : Tables v.valuationSubring owner r P}
    {d : ∀ e, Fin (r e) → K} {p : ∀ e, Price.Law (Fin (r e))}
    (h : Prepared v owner r a T M G S d p) (hS : Certified v owner r a S d p) :
    orbitInf v owner r a T M = cost v owner r a T M G := by
  obtain ⟨H,c,hc,hm,hs,he⟩ := h.data
  rw [← he]
  apply IsLeast.csInf_eq
  refine ⟨⟨H,rfl⟩,Set.forall_mem_range.mpr ((prepared_min h.unit hc hm hs).mpr ?_)⟩
  intro L
  rw [certified_attain v _ _ _ _ _ _ hS]
  exact certified_bound v _ _ _ _ _ _ hS L

end
end SmithGauge
