import SmithResidueEdge

/-! A residue support certificate for the global infimum on the whole
gauge orbit. The field need not have divisible log lengths. -/
namespace SmithGauge
open Matrix Finset SmithMixed
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (a : E → ℝ)
    {P : V → Type} [∀ x, Fintype (P x)]
    (T : Tables v.valuationSubring owner r P) (d : ∀ e, Fin (r e) → K)
    (p : ∀ e, Price.Law (Fin (r e)))

def ambient : Tables K owner r P := fun x => castTable v (T x)

def diagBonds : Bonds K r := fun e => diagonal (d e)

structure Certified : Prop where
  positive : ∀ e, 0 < a e
  perfect : ∀ e i, d e i ≠ 0
  unit : ∀ x, ∃ i, v (T x i : K) = 1
  law : ∀ e, Gibbs v (a e) (d e) (p e)
  balance : ∀ x, Balanced v (residueTable v (T x))
    (fun h : Ends owner x => p h.val.1)

/-- This lower bound compares directly to every family of invertible
maps over the valued field, even when two ends have the same owner. -/
theorem certified_bound (h : Certified v owner r a T d p) (G : Moves K r) :
    (∑ e, logCost v (a e) (diagonal (d e))) ≤
      cost v owner r a (ambient v owner r T) (diagBonds r d) G := by
  choose W U z hG hU using fun j : Half E => factor_adapted v (G j) (p j.1)
  let c (j : Half E) := lawCost v (p j.1) (z j)
  have hv (x : V) : (∑ i : Ends owner x, c i.val) ≤
      vertex v (move owner r (ambient v owner r T) G x) := by
    unfold move
    simp only [hG]
    exact balanced_vertex v (T x) (fun i => U i.val) (fun i => W i.val)
      (fun i => z i.val) _ (h.unit x) (h.balance x) (fun i => hU i.val)
  have hb (e : E) :
      logCost v (a e) (diagonal (d e)) - c (e,false) - c (e,true) ≤
        logCost v (a e) (pair (diagBonds r d e) (G (e,false)) (G (e,true))) := by
    rw [hG,hG]
    exact balanced_edge v (d e) (h.perfect e) (a e) (h.positive e) (p e) (h.law e)
      _ _ _ _ _ _ (hU (e,false)) (hU (e,true))
  have hs := sum_le_sum (s := univ) (fun x _ => hv x)
  have he := sum_le_sum (s := univ) (fun e _ => hb e)
  rw [Fintype.sum_fiberwise owner c,Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool, sum_add_distrib] at hs
  rw [sum_sub_distrib,sum_sub_distrib] at he
  unfold cost
  linarith only [hs,he]

theorem certified_attain (h : Certified v owner r a T d p) :
    cost v owner r a (ambient v owner r T) (diagBonds r d) 1 =
      ∑ e, logCost v (a e) (diagonal (d e)) := by
  have he (x : V) : vertex v (move owner r (ambient v owner r T) 1 x) = 0 := by
    change vertex v (act (fun _ => 1) (castTable v (T x))) = 0
    rw [act_one,unit_vertex v _ (h.unit x)]
  simp [cost,he,diagBonds,pair]

theorem certified_inf (h : Certified v owner r a T d p) :
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) =
      ∑ e, logCost v (a e) (diagonal (d e)) := by
  apply IsLeast.csInf_eq
  exact ⟨⟨1,certified_attain v owner r a T d p h⟩,
    Set.forall_mem_range.mpr (certified_bound v owner r a T d p h)⟩

end
end SmithGauge
