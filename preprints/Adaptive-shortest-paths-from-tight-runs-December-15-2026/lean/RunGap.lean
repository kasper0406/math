import PredictBase
namespace CycleSSSP.Prediction
noncomputable section

variable {V : Type} {E : Graph V} {P D : Labels V} {x y : V} {z w : ℝ}

/-- The tail of an edge realizing a first gap is already exact,
even if it has no settled flag and the edge has length zero. -/
theorem first_edge (nn : Nonneg E) (real : ∀ a c, D a c → Walk E P a c)
    (tail : D x z) (edge : E x y w) (g : First E P D y (z+w)) :
    Least (Walk E P) x z ∧ Least (Walk E P) y (z+w) := by
  have small : ∀ a c, c < z+w → ¬ Gap E P D a c :=
    fun a c lt h => lt.not_ge (g.2 a c h)
  have last : Least (Walk E P) y (z+w) := by
    refine ⟨.step (real _ _ tail) edge,?_⟩
    intro q r
    by_contra! h
    obtain ⟨u,d,b⟩ := below_gap nn small r h
    exact g.1.2 ⟨u,d,b.trans h.le⟩
  refine ⟨⟨real _ _ tail,?_⟩,last⟩
  intro t r
  have := last.2 (t+w) (.step r edge)
  linarith

/-- An exact label cannot be undercut by any future walk-based offer. -/
theorem stable (opt : Least (Walk E P) x z) (record : D x z)
    (real : ∀ a c, D a c → Walk E P a c) (q : ℝ) : ¬ Gap E P D x q := by
  intro g
  apply g.2
  refine ⟨z,record,opt.2 _ ?_⟩
  rcases g.1 with h|⟨a,c,w,d,e,rfl⟩
  · exact .start h
  · exact .step (real _ _ d) e

#print axioms first_edge
#print axioms stable
end
end CycleSSSP.Prediction
