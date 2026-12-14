import SmithCertifiedLocal
import SmithCertifiedProduct
import SmithNecessaryDense

/-! A complete minimality criterion on the gauge orbit for normalized
networks with nonzero diagonal bonds, over fields with dense log lengths. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (a : E → ℝ)
    {P : V → Type} [∀ x, Fintype (P x)]
    (T : Tables v.valuationSubring owner r P) (d : ∀ e, Fin (r e) → K)
    (p : ∀ e, Price.Law (Fin (r e)))

theorem certified_iff (hv : DenseLengths v)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (ha : ∀ e, 0 < a e) (hd : ∀ e i, d e i ≠ 0)
    (ht : ∀ x, ∃ i, v (T x i : K) = 1) (hp : ∀ e, Gibbs v (a e) (d e) (p e)) :
    Certified v owner r a T d p ↔
      ∀ G, cost v owner r a (ambient v owner r T) (diagBonds r d) 1 ≤
        cost v owner r a (ambient v owner r T) (diagBonds r d) G := by
  constructor
  · intro h G
    rw [certified_attain v _ _ _ _ _ _ h]
    exact certified_bound v _ _ _ _ _ _ h G
  · intro h
    refine ⟨ha,hd,ht,hp,fun x => ?_⟩
    exact necessary_dense v (T x) (fun i : Ends owner x => a i.val.1)
      (fun i => d i.val.1) (fun i => p i.val.1) hv
      (fun i => ha i.val.1) (fun i => hd i.val.1) (ht x) (fun i => hp i.val.1)
      (local_of_min v owner r a T d x hne (ht x) h)

end
end SmithGauge
