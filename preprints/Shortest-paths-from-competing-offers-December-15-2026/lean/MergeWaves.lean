import MergePlan

namespace CycleSSSP.Merge
noncomputable section
variable {V R : Type} (E : Graph V) (G : Graph R) (U : V → ℝ)
  (D a : R → ℝ) (heavy sent : R → Prop) (time : R → ℕ)

/-- Summary of a root execution. Time counts extractions of heavy roots.
Expanded light roots share the time of the heavy root that started the wave. -/
structure Waves : Prop where
  nn : Nonneg G
  large : ∀ x, heavy x → sent x
  idle : ∀ x, ¬ sent x → a x = D x
  decreased : ∀ x, a x ≤ D x
  initial : ∀ x y c, G x y c → ¬ heavy x → heavy y → a y ≤ D x+c
  quiet : ∀ x y c, G x y c → ¬ heavy x → ¬ heavy y → D y ≤ D x+c
  pending : ∀ x y c, G x y c → sent x → heavy y →
    time x < time y → a y ≤ a x+c
  later : ∀ x y, sent x → heavy y → time y ≤ time x → a y ≤ a x
  skipped : ∀ x y c, G x y c → sent x → ¬ sent y → D y ≤ a x+c
  winner : ∀ y, sent y → ¬ heavy y →
    ∃ x c, G x y c ∧ a x+c = a y ∧ a y < D y

variable {E G U D a heavy sent time}

theorem big_ok (s : Waves G D a heavy sent time)
    {x y c} (e : G x y c) (h : heavy y) : a y ≤ a x+c := by
  by_cases p : sent x
  · rcases lt_or_ge (time x) (time y) with l|l
    · exact s.pending _ _ _ e p h l
    · exact (s.later _ _ p h l).trans (by linarith [s.nn _ _ _ e])
  rw [s.idle x p]
  exact s.initial _ _ _ e (fun b => p (s.large _ b)) h

theorem unused_ok (s : Waves G D a heavy sent time)
    {x y c} (e : G x y c) (h : ¬ sent y) : a y ≤ a x+c := by
  rw [s.idle y h]
  by_cases p : sent x
  · exact s.skipped _ _ _ e p h
  rw [s.idle x p]
  exact s.quiet _ _ _ e (fun b => p (s.large _ b)) (fun b => h (s.large _ b))

theorem root_clash (s : Waves G D a heavy sent time) : Competition G D a := by
  intro x y w e l
  exact s.winner y (Classical.byContradiction (fun h => l.not_ge (unused_ok s e h)))
    (fun h => l.not_ge (big_ok s e h))

variable (E : Graph V) (G : Graph R) (d U : V → ℝ) (D : R → ℝ)
  (root : R → V) (owner : V → R) (off : V → ℝ)
def Lift (a : R → ℝ) (x : V) := a (owner x) + off x

/-- Each tree sends toward child vertices. Incoming edges at its root
are recorded in the smaller graph unless they are internal. -/
structure Trees : Prop where
  nn : Nonneg E
  dist : ∀ v, 0 ≤ off v
  anchor : ∀ x, owner (root x) = x
  zero : ∀ x, off (root x) = 0
  baseline : ∀ x, D x = U (root x)
  route : ∀ x, d x ≤ d (root (owner x)) + off x
  child : ∀ x, x ≠ root (owner x) → D (owner x)+off x < U x ∧
    ∃ u w, E u x w ∧ owner u = owner x ∧ off u+w = off x
  quote : ∀ u y w, E u (root y) w → owner u ≠ y → G (owner u) y (off u+w)
  source : ∀ x y c, G x y c → ∃ u w, E u (root y) w ∧ owner u = x ∧ off u+w = c

variable {E G d U D root owner off}

theorem projected (s : Trees E G d U D root owner off)
    (w : Waves G D a heavy sent time) (upper : ∀ x, d (root x) ≤ a x) :
    Trial E d U (Lift owner off a) := by
  have anchor (x) : Lift owner off a (root x) = a x := by
    simp [Lift,s.anchor,s.zero]
  constructor
  · intro x
    exact (s.route x).trans (add_le_add_left (upper _) _)
  · intro x
    by_cases h : x = root (owner x)
    · calc
        Lift owner off a x = a (owner x) := (congrArg (Lift owner off a) h).trans (anchor _)
        _ ≤ D (owner x) := w.decreased _
        _ = U x := (s.baseline _).trans (congrArg U h.symm)
    · exact (add_le_add_left (w.decreased _) _).trans (s.child _ h).1.le
  · intro x y b e l
    by_cases h : y = root (owner y)
    · have h' : E x (root (owner y)) b := h ▸ e
      have p := (congrArg (Lift owner off a) h).trans (anchor _)
      unfold Lift at l
      rw [show a (owner y) + off y = a (owner y) from p] at l
      have ne : owner x ≠ owner y := by
        intro g
        rw [g] at l
        linarith [s.dist x,s.nn _ _ _ e]
      obtain ⟨z,c,i,j,g⟩ := root_clash w _ _ _ (s.quote _ _ _ h' ne)
        (by linarith)
      obtain ⟨u,t,edge,q,k⟩ := s.source _ _ _ i
      refine ⟨u,t,?_,?_,?_⟩
      · rwa [← h] at edge
      · rw [p]
        unfold Lift
        rw [q]
        linarith
      · rw [p]
        exact g.trans_eq ((s.baseline _).trans (congrArg U h.symm))
    · obtain ⟨c,u,t,i,j,k⟩ := s.child _ h
      refine ⟨u,t,i,?_,(add_le_add_left (w.decreased _) _).trans_lt c⟩
      unfold Lift
      rw [j,add_assoc,k]

theorem budget {m b k e n cap work : ℕ}
    (mass : b*k ≤ n+m) (enough : cap ≤ b)
    (count : work ≤ m+n+cap*k+e) :
    work ≤ 2*(m+n)+e := by
  have h := Nat.mul_le_mul_right k enough
  omega

#print axioms big_ok
#print axioms unused_ok
#print axioms root_clash
#print axioms projected
#print axioms budget
end
end CycleSSSP.Merge
