import WindowExecution

namespace WindowSSSP
noncomputable section
variable {V : Type} (E : Arcs V) (Q : Offers V)

/-- Start from any available seed. -/
inductive Walk : V → ℝ → Prop
  | start {v z} : Q v z → Walk v z
  | step {u v z w} : Walk u z → E u v w → Walk v (z+w)

def Best (v : V) (c : ℝ) :=
  Walk E Q v c ∧ ∀ z, Walk E Q v z → c ≤ z

variable {E Q} {d : V → ℝ} {D : Offers V} {B : ℝ}

theorem optimal_triangle (best : ∀ v, Best E Q v (d v))
    (pos : ∀ u v w, E u v w → 0 ≤ w) : Triangle d E :=
  fun u v _ e => ⟨pos _ _ _ e,(best v).2 _ (.step (best u).1 e)⟩

theorem initial (best : ∀ v, Best E Q v (d v))
    (pos : ∀ u v w, E u v w → 0 ≤ w)
    (seed : ∀ v z, Q v z → 0 ≤ z ∧ z < B) :
    Cover d E (fun _ => True) 0 B Q := by
  have nonneg (v z) (m : Walk E Q v z) : 0 ≤ z := by
    induction m with
    | start e => exact (seed _ _ e).1
    | step _ e ih => exact add_nonneg ih (pos _ _ _ e)
  constructor
  · intro v z q
    have le := (best v).2 z (.start q)
    exact ⟨⟨trivial,nonneg _ _ (best v).1,le.trans_lt (seed _ _ q).2⟩,le,(seed _ _ q).2⟩
  · intro v l
    suffices go : ∀ x z, Walk E Q x z → z = d x → z < B →
        Tight d E (fun _ => True) 0 B Q x from go v _ (best v).1 rfl l.2.2
    intro x z w
    induction w with
    | @start x z e =>
      rintro rfl lt
      exact .start ⟨trivial,(seed _ _ e).1,lt⟩ e
    | @step u x z c prev e ih =>
      intro eq lt
      have p := pos _ _ _ e
      have le := (best u).2 _ prev
      have opp := (optimal_triangle best pos _ _ _ e).2
      have b : z = d u := by linarith
      exact .step (ih b (by linarith)) e p (by linarith)
        ⟨trivial,nonneg _ _ (best x).1,by linarith⟩

/-- All vertices are reachable here. Existence of finite minima and the
construction of a semantic recursion from the actual queues are external. -/
theorem shortest_paths (best : ∀ v, Best E Q v (d v))
    (pos : ∀ u v w, E u v w → 0 ≤ w)
    (seed : ∀ v z, Q v z → 0 ≤ z ∧ z < B)
    (cap : ∀ v, 0 ≤ d v ∧ d v < B)
    (r : Run d E (fun _ => True) 0 B Q D) :
    ∀ v c, D v c ↔ Best E Q v c := by
  have sol := run_exact r (optimal_triangle best pos) (fun v _ => (cap v).1)
    (initial best pos seed)
  intro v c
  rw [sol v c]
  constructor
  · rintro ⟨_,rfl⟩
    exact best v
  · intro b
    exact ⟨⟨trivial,cap v⟩,le_antisymm (b.2 _ (best v).1) ((best v).2 _ b.1)⟩

#print axioms optimal_triangle
#print axioms initial
#print axioms shortest_paths
end
end WindowSSSP
