import SmithWeakOrbit

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0) (φ : K →+* L)
    (hφ : ∀ x, w (φ x) = v x) (hD : DenseImage w φ)
    (F : (∀ x,Q x) → K)

include hφ hD in
theorem completion (h : TreeIncidence owner) (p : E → ℝ) (hp : ∀ e, 0 < p e)
    (a : ∀ x,Q x) (ha : F a ≠ 0) :
    treeInf v owner p F = treeInf w owner p (fun x => φ (F x)) := by
  obtain ⟨s,U,N,he,hf,hi⟩ := h.realize_inf v owner p F hp a ha
  have hh : Approx (fun _ : Unit => w) (fun _ => φ) := by
    intro x ε hε
    obtain ⟨z,hz⟩ := hD (x ()) (ε ()) (hε ())
    exact ⟨z,fun _ => hz⟩
  rw [hi,FullCuts.all_map owner s p U N F w φ hf hp a ha he]
  exact congrArg sInf (ranges owner s U N (fun _ : Unit => v) (fun _ => w)
    (fun _ => φ) (fun _ => hφ) hh () p)

include hφ hD in
theorem price (h : TreeIncidence owner) (b : E → ℝ) (l : ℝ)
    (hb : ∀ e, 0 < b e) (hl : 0 < l) :
    treePrice v owner F b l = treePrice w owner (fun x => φ (F x)) b l := by
  by_cases hn : F = 0
  · subst F
    rw [show (fun x => φ ((0 : (∀ x,Q x) → K) x)) = 0 by ext; simp,treePrice_zero,treePrice_zero]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have hn' : (fun x => φ (F x)) ≠ 0 := fun h =>
    (map_ne_zero_iff _ φ.injective).mpr ha (congrFun h a)
  rw [treePrice_nonzero _ _ _ _ _ hn,treePrice_nonzero _ _ _ _ _ hn',
    completion owner v w φ hφ hD F h _ (fun e => div_pos hl (hb e)) a ha]

#print axioms price

end
end SmithGauge.Weak
