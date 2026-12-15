import CycleBase

/-! Additive witness accounting. Costs use reals and labels are relations.
A hop budget describes the part traversed without charging its arc lengths. -/
namespace CycleSSSP.Interval
noncomputable section
variable {V : Type} {E : Graph V} {P Q : Labels V} {H : V → Prop}
variable {u v : V} {a b c z w e B : ℝ} {k t i : ℕ}

inductive Route (E : Graph V) (x : V) : V → ℕ → Prop
  | here : Route E x x 0
  | more {y z w i} : Route E x y i → E y z w → Route E x z (i+1)

theorem travel (bound : ∀ x y r, E x y r → r ≤ 2*a)
    (start : Upper E P u c) (path : Route E u v i) :
    Upper E P v (c + i*(2*a)) := by
  induction path with
  | here => simpa
  | more _ edge ih =>
    obtain ⟨d,p,l⟩ := ih
    refine ⟨_,.step p edge,?_⟩
    push_cast
    linarith [bound _ _ _ edge]

/-- Every free emission on an origin's path is charged before its purchase.
The last block can be a previously emitted branch arriving after payment. -/
inductive Token (E : Graph V) (P : Labels V) (k : ℕ) : V → ℝ → ℕ → Prop
  | initial {x c} : P x c → Token E P k x c 0
  | emit {x y c i j t} : Token E P k x c i → Route E x y j →
      j ≤ t → i+t < k → Token E P k y c (i+t)

theorem token_cost (pos : 0 ≤ a) (bound : ∀ x y r, E x y r → r ≤ 2*a)
    (h : Token E P k v c i) : Upper E P v (c+i*(2*a)) := by
  induction h with
  | initial s => exact ⟨_,.start s,by simp⟩
  | emit _ r cost _ ih =>
    obtain ⟨d,p,l⟩ := travel bound ih r
    refine ⟨d,p,l.trans ?_⟩
    push_cast
    have := Nat.cast_le (α := ℝ) |>.mpr cost
    nlinarith

/-- A token can be consumed once on a witness. Every subsequent extension
pays the actual length. -/
inductive Located (E : Graph V) (P : Labels V) (k : ℕ) : V → ℝ → Prop
  | convert {x y c i t} : Token E P k x c i → i < k →
      Route E x y t → t < k → Located E P k y c
  | extend {x y c w} : Located E P k x c → E x y w → Located E P k y (c+w)

theorem located_cost (pos : 0 ≤ a) (bound : ∀ x y r, E x y r → r ≤ 2*a)
    (h : Located E P k v c) : Upper E P v (c+4*k*a) := by
  induction h with
  | convert token hi path ht =>
    obtain ⟨d,p,l⟩ := travel bound (token_cost pos bound token) path
    refine ⟨d,p,l.trans ?_⟩
    have := Nat.cast_le (α := ℝ) |>.mpr hi.le
    have := Nat.cast_le (α := ℝ) |>.mpr ht.le
    nlinarith
  | extend _ edge ih =>
    obtain ⟨d,p,l⟩ := ih
    exact ⟨_,.step p edge,by linarith⟩

/-- The carry r has a witness somewhere in its current marked block.
There are at most t hops to the next block or to any current member. -/
theorem carry (pos : 0 ≤ a) (bound : ∀ x y r, E x y r → r ≤ 2*a)
    (start : Upper E P u (c+e)) (path : Route E u v i) (length : i ≤ t) :
    Upper E P v ((c+2*t*a)+e) := by
  obtain ⟨d,p,l⟩ := travel bound start path
  have := Nat.cast_le (α := ℝ) |>.mpr length
  exact ⟨d,p,by nlinarith⟩

theorem round_down (m : Upper E P v (c+4*k*a)) (p : Upper E P v (w+4*k*a))
    (near : min c w ≤ z+k*a) : Upper E P v (z+5*k*a) := by
  rcases le_total c w with h|h
  · rw [min_eq_left h] at near
    obtain ⟨d,r,l⟩ := m
    exact ⟨d,r,by linarith⟩
  · rw [min_eq_right h] at near
    obtain ⟨d,r,l⟩ := p
    exact ⟨d,r,by linarith⟩

structure Residual (E : Graph V) (P : Labels V) (H : V → Prop)
    (B e : ℝ) (f : V → ℝ) : Prop where
  cap : ∀ x, f x ≤ B
  seed : ∀ x c, P x c → f x ≤ c
  step : ∀ x y w, E x y w → ¬H x → f y ≤ f x+w
  witness : ∀ x, f x < B → Upper E P x (f x+e)

structure Estimate (E : Graph V) (P : Labels V) (B e : ℝ) (l : V → ℝ) : Prop where
  cap : ∀ x, l x ≤ B
  seed : ∀ x c, P x c → l x ≤ c
  step : ∀ x y w, E x y w → l y ≤ l x+w
  witness : ∀ x, l x < B → Upper E P x (l x+e)

variable {f g l : V → ℝ}
theorem feasible (est : Estimate E P B e l) (p : Walk E P v z) : l v ≤ z := by
  induction p with
  | start s => exact est.seed _ _ s
  | step _ edge ih => exact (est.step _ _ _ edge).trans (add_le_add_left ih _)

theorem recombine (nn : Nonneg E) (r : Residual E P H B e f)
    (upper : ∀ x z, Q x z → Upper E P x (z+e))
    (keep : ∀ x, H x → f x < B → ∃ z, Q x z ∧ z ≤ f x)
    (full : Solves E Q B (fun x z => g x = z ∧ z < B))
    (cap : ∀ x, g x ≤ B) :
    Estimate E P B e (fun x => min (f x) (g x)) := by
  have dominated (x z) (p : Walk E Q x z) : g x ≤ z := by
    by_cases h : z < B
    · obtain ⟨t,⟨eq,_⟩,le⟩ := full.covers _ _ p h
      exact eq.le.trans le
    · exact (cap x).trans (le_of_not_gt h)
  have attained (x) (h : g x < B) := (full.attains x _ ⟨rfl,h⟩).1
  have step (x y w) (edge : E x y w) : g y ≤ g x+w := by
    by_cases h : g x < B
    · exact dominated _ _ (.step (attained _ h) edge)
    · linarith [cap y,nn _ _ _ edge]
  have restore (x z) (p : Walk E Q x z) : Upper E P x (z+e) := by
    induction p with
    | start s => exact upper _ _ s
    | step _ edge ih =>
      obtain ⟨d,s,h⟩ := ih
      exact ⟨_,.step s edge,by linarith⟩
  refine ⟨fun x => (min_le_left _ _).trans (r.cap x),
    fun x z p => (min_le_left _ _).trans (r.seed x z p),?_,?_⟩
  · intro x y w edge
    rw [← min_add_add_right]
    refine le_min ?_ ((min_le_right _ _).trans (step _ _ _ edge))
    by_cases hx : H x
    · have h : g x ≤ f x := by
        by_cases small : f x < B
        · obtain ⟨z,q,b⟩ := keep _ hx small
          exact (dominated _ _ (.start q)).trans b
        · exact (cap x).trans (le_of_not_gt small)
      exact (min_le_right _ _).trans ((step _ _ _ edge).trans (by linarith))
    · exact (min_le_left _ _).trans (r.step _ _ _ edge hx)
  · intro x
    rcases le_total (f x) (g x) with h|h
    · rw [min_eq_left h]
      exact r.witness x
    · rw [min_eq_right h]
      exact fun b => restore _ _ (attained _ b)

#print axioms travel
#print axioms token_cost
#print axioms located_cost
#print axioms carry
#print axioms round_down
#print axioms feasible
#print axioms recombine
end
end CycleSSSP.Interval
