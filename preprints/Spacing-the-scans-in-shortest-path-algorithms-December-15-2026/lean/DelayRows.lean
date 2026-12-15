import CycleBase

namespace CycleSSSP.Delayed
noncomputable section
variable {V : Type} (E : Graph V) (a d : V → ℝ) (h b : V → ℕ)

/-- Directly improved by an exact warm broadcast, or reached by a
tight path starting with one. Dates bound exact *transmission*. -/
inductive Deadline : V → ℕ → Prop
  | first {x y w} : a x = d x → E x y w → d y = d x+w → Deadline y (h y)
  | next {x y w t} : Deadline x t → E x y w → d y = d x+w →
      Deadline y (max (h y) (t+b y))

/-- The state before processing a tick includes offers delivered at
earlier ticks. An idle row with an improved price has already sent it
or has an appointment. The warm broadcast does not impose a gap. -/
structure Run (f : ℕ → V → ℝ) (scan : ℕ → V → Prop) : Prop where
  low : ∀ t x, d x ≤ f t x
  mono : ∀ x t u, t ≤ u → f u x ≤ f t x
  warm : ∀ x y w, E x y w → f 0 y ≤ a x+w
  send : ∀ x y w t, E x y w → scan t x → f (t+1) y ≤ f t x+w
  live : ∀ x t, f t x = d x → a x ≠ d x →
    ∃ r, r ≤ max (h x) (t+(b x-1)) ∧ scan r x ∧ f r x = d x
  initial : ∀ x, f 0 x = d x → a x ≠ d x →
    ∃ r, r ≤ h x ∧ scan r x ∧ f r x = d x
  strict : ∀ x t u, t < u → scan t x → scan u x → f u x < f t x
  trigger : ∀ x t, scan t x → f t x < a x

variable {E a d h b} {f : ℕ → V → ℝ} {scan : ℕ → V → Prop}
    {x : V} {t : ℕ}

theorem booking {z r l k : ℕ} (pos : 0 < k) (old : l ≤ z)
    (appointment : r ≤ max (z+1) (max t (l+k))) :
    r ≤ max t ((z+1)+(k-1)) := by omega

theorem broadcast (run : Run E a d h b f scan) (pos : ∀ x, 0 < b x)
    (p : Deadline E a d h b x t) :
    a x = d x ∨ ∃ r, r ≤ t ∧ scan r x ∧ f r x = d x := by
  induction p with
  | @first x y w exactX e eq =>
    by_cases ok : a y = d y
    · exact Or.inl ok
    apply Or.inr
    apply run.initial _ _ ok
    exact le_antisymm (by linarith [run.warm _ _ _ e]) (run.low _ _)
  | @next x y w z _ e eq ih =>
    by_cases ok : a y = d y
    · exact Or.inl ok
    apply Or.inr
    rcases ih with hx|⟨j,le,s,m⟩
    · have a0 : f 0 y = d y :=
        le_antisymm (by linarith [run.warm _ _ _ e]) (run.low _ _)
      obtain ⟨r,l,v,k⟩ := run.initial y a0 ok
      exact ⟨r,l.trans (le_max_left _ _),v,k⟩
    · have a1 : f (j+1) y = d y :=
        le_antisymm (by linarith [run.send _ _ _ _ e s]) (run.low _ _)
      obtain ⟨r,l,v,k⟩ := run.live _ _ a1 ok
      exact ⟨r,by have := pos y; omega,v,k⟩

theorem last (run : Run E a d h b f scan) (pos : ∀ x, 0 < b x)
    (p : Deadline E a d h b x t) {u : ℕ} (sent : scan u x) : u ≤ t := by
  rcases broadcast run pos p with exactX|⟨r,le,s,m⟩
  · linarith [run.low u x,run.trigger x u sent]
  by_contra! no
  linarith [run.low u x,run.strict x r u (by omega) s sent]

theorem final_price (run : Run E a d h b f scan) (pos : ∀ x, 0 < b x)
    (initial : ∀ x, f 0 x ≤ a x) {u : ℕ} (p : Deadline E a d h b x t)
    (after : t ≤ u) : f u x = d x := by
  apply le_antisymm _ (run.low _ _)
  rcases broadcast run pos p with exactX|⟨r,le,_,m⟩
  · exact (run.mono _ 0 _ (Nat.zero_le u)).trans ((initial _).trans_eq exactX)
  exact (run.mono _ _ _ (le.trans after)).trans_eq m

/-- Earlier than planned service absorbs past delay on a route. -/
theorem lag {p q z k : ℕ} (early : p ≤ z) :
    max q (z+k) - q ≤ (z-p) + (p+k-q) := by omega

/-- A nonempty list of separated scans, indexed by last tick and count. -/
inductive Spaced (r k : ℕ) : ℕ → ℕ → Prop
  | start {s} : r ≤ s → Spaced r k s 1
  | next {s u n} : Spaced r k s n → s+k ≤ u → Spaced r k u (n+1)

theorem volume {r k n : ℕ} (l : Spaced r k t n) : r + n*k ≤ t+k := by
  induction l with
  | start m => simp; omega
  | next _ _ ih => rw [Nat.add_mul,one_mul]; omega

theorem charge (run : Run E a d h b f scan) (pos : ∀ x, 0 < b x)
    (p : Deadline E a d h b x t) {u n : ℕ} (sent : scan u x)
    (l : Spaced (h x) (b x) u n) : n*b x ≤ b x+(t-h x) := by
  have := last run pos p sent
  have := volume l
  omega

#print axioms booking
#print axioms broadcast
#print axioms last
#print axioms final_price
#print axioms lag
#print axioms volume
#print axioms charge
end
end CycleSSSP.Delayed
