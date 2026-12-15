import MergePlan

namespace CycleSSSP.Origins
open Merge
noncomputable section
variable {V : Type} (E : Graph V) (a : V → ℝ)

/-- A possible sequence of claims between old roots. All costs include
the distance from the local root to the original tail. -/
inductive Claims (r : V) : V → ℝ → Prop
  | start : Claims r r (a r)
  | link {x y t w} : Claims r x t → E x y w → t+w < a y → Claims r y (t+w)

variable {E a} {r x y : V} {t w : ℝ}

theorem floor (nonneg : Nonneg E) (p : Claims E a r x t) : a r ≤ t := by
  induction p with
  | start => exact le_rfl
  | link _ e _ ih => exact ih.trans (le_add_of_nonneg_right (nonneg _ _ _ e))

theorem sorted_safe (nonneg : Nonneg E) (p : Claims E a r x t)
    (e : E x y w) (claim : t+w < a y) (old : a y ≤ a r) : False := by
  linarith [floor nonneg p,nonneg _ _ _ e]

/-- At completion an in-component probe is closed under all affordable
offers. Across components the topological index can only increase. -/
structure Probe (E : Graph V) (a : V → ℝ) (r : V) (cc : V → ℕ)
    (seen : V → Prop) (cost : V → ℝ) : Prop where
  start : seen r ∧ cost r = a r
  order : ∀ x y w, E x y w → a r+w < a y → cc x ≤ cc y
  closed : ∀ x y w, E x y w → cc x = cc r → cc y = cc r →
    seen x → cost x+w < a y → seen y ∧ cost y ≤ cost x+w

variable {cc : V → ℕ} {seen : V → Prop} {cost : V → ℝ}

theorem projection (nonneg : Nonneg E) (h : Probe E a r cc seen cost)
    (p : Claims E a r x t) : cc r < cc x ∨ (cc x = cc r ∧ seen x ∧ cost x ≤ t) := by
  induction p with
  | start => exact Or.inr ⟨rfl,h.start.1,h.start.2.le⟩
  | @link x y t w p e l ih =>
    have ord := h.order x y w e (by linarith [floor nonneg p])
    rcases ih with g|⟨c,s,b⟩
    · exact Or.inl (g.trans_le ord)
    rcases (c.ge.trans ord).eq_or_lt with same|g
    · obtain ⟨d,v⟩ := h.closed x y w e c same.symm s (by linarith)
      exact Or.inr ⟨same.symm,d,by linarith⟩
    exact Or.inl g

theorem light_safe (nonneg : Nonneg E) (h : Probe E a r cc seen cost)
    (p : Claims E a r x t) (e : E x y w) (claim : t+w < a y)
    (earlier : cc y ≤ cc r) (localOrder : cc y = cc r → seen y → False) : False := by
  rcases projection nonneg h (Claims.link p e claim) with l|⟨c,s,_⟩
  · exact l.not_ge earlier
  exact localOrder c s

/-- After the final pass, every root is safe, and each non-root has
a permanent parent witnessing its final value. -/
theorem finish {d f : V → ℝ} (low : ∀ x, d x ≤ f x) (high : ∀ x, f x ≤ a x)
    (root : V → Prop)
    (safe : ∀ x y w, E x y w → root y → a y ≤ f x+w)
    (support : ∀ y, ¬ root y → f y < a y ∧ ∃ x w, E x y w ∧ f x+w = f y) :
    Trial E d a f := by
  refine ⟨low,high,?_⟩
  intro x y w e l
  obtain ⟨c,z,b,k,q⟩ := support y (fun r => l.not_ge ((high _).trans (safe _ _ _ e r)))
  exact ⟨z,b,k,q,c⟩

#print axioms floor
#print axioms sorted_safe
#print axioms projection
#print axioms light_safe
#print axioms finish
end
end CycleSSSP.Origins
