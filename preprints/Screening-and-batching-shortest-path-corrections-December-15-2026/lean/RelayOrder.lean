import RelayRace

namespace CycleSSSP.RelayOrder
open RelayScreen RelayRace
noncomputable section

variable {V : Type} (E : Graph V) (Q : Labels V) (U f d : V → ℝ)
  (rank h : V → ℕ)

def Forward : Graph V := fun x y w => E x y w ∧ rank x < rank y

/-- The order is reverse finish order. For an edge seen below the
barrier, the head is reached. It finishes first unless it is on the
current stack. In the latter case its height cannot exceed the tail's
if discovery arcs strictly increase height. Unreached f values equal U. -/
structure Visits : Prop where
  start : ∀ x t, Q x t → f x < U x
  edge : ∀ x y w, E x y w → f x < U x → f x+w < U y →
    f y < U y ∧ (rank x < rank y ∨ h y ≤ h x)

variable {E Q U f d rank h} {P : Labels V} {out : V → ℝ} {v : V}

/-- A forward pass misses precisely the improved optima that have no
strictly ordered guarded witness. -/
theorem hit (opt : ∀ x, Least (Walk E P) x (d x))
    (seen : ∀ x, Walk E P x (out x))
    (pass : Closed (Forward E rank) Q U out) :
    out v = d v ↔ d v = U v ∨ Guard (Forward E rank) Q U v (d v) := by
  constructor
  · intro eq
    rw [← eq]
    exact (result pass v).1
  · intro win
    exact le_antisymm ((result pass v).2 _ win) ((opt v).2 _ (seen v))

/-- The visibility test is needed only on optimal guarded extensions.
The first price itself need not be optimal. -/
theorem visible (a : Launch E P Q U)
    (opt : ∀ x, Least (Walk E P) x (d x)) (vis : Visits E Q U f rank h)
    (safe : ∀ x y w, E x y w → d x < U x → d y < U y → d x+w = d y →
      f x < U x → f x+w < U y ∧ h x < h y)
    {c : ℝ} (p : Guard E Q U v c) (eq : c = d v) :
    f v < U v ∧ Guard (Forward E rank) Q U v c := by
  have real (x t) (r : Guard E Q U x t) : Walk E P x t := by
    induction r with
    | start s _ => exact RelayScreen.restore a (fun _ _ _ e => e) (.start s)
    | step _ e _ ih => exact .step ih e
  induction p with
  | start s l => exact ⟨vis.start _ _ s,.start s l⟩
  | @step x y z w p e l ih =>
    have u := (opt x).2 _ (real _ _ p)
    have b := (opt y).2 _ (.step (opt x).1 e)
    have k : z = d x := by linarith
    have old : z < U x := by cases p <;> assumption
    obtain ⟨r,t⟩ := ih k
    obtain ⟨o,j⟩ := safe x y w e (by linarith) (by linarith) (by linarith) r
    obtain ⟨m,dir⟩ := vis.edge x y w e r o
    exact ⟨m,.step t ⟨e,dir.resolve_right j.not_ge⟩ l⟩

theorem sufficient (a : Launch E P Q U)
    (opt : ∀ x, Least (Walk E P) x (d x)) (vis : Visits E Q U f rank h)
    (safe : ∀ x y w, E x y w → d x < U x → d y < U y → d x+w = d y →
      f x < U x → f x+w < U y ∧ h x < h y)
    (seen : ∀ x, Walk E P x (out x))
    (pass : Closed (Forward E rank) Q U out) : out = d := by
  funext x
  apply (hit opt seen pass).2
  rcases split a (opt x).1 with l|⟨z,g,b⟩
  · exact Or.inl (le_antisymm ((opt x).2 _ (a.old x)) l)
  have path : Walk E Q x z := by
    clear b
    induction g with
    | start s _ => exact .start s
    | step _ e _ ih => exact .step ih e
  have eq := le_antisymm b ((opt x).2 _ (RelayScreen.restore a (fun _ _ _ e => e) path))
  exact Or.inr (eq ▸ (visible a opt vis safe g eq).2)

#print axioms hit
#print axioms visible
#print axioms sufficient
end
end CycleSSSP.RelayOrder
