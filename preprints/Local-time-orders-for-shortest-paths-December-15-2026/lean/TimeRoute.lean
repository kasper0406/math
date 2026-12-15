import TimeCover

namespace CycleSSSP.Appointments
noncomputable section
variable {V : Type} (E : Graph V) (p d : V → ℝ) (b : ℕ)

structure Schedule where
  N : ℕ
  rank : V → ℕ
  idx : V → V → ℝ → ℝ → ℕ
  zero : ∀ x y, E x y 0 → rank x < rank y
  existsAt : ∀ x y w t, E x y w → Scheduled p b x y w t → idx x y w t < N
  incident : ∀ x y z w c t u, E x y w → E y z c →
    Scheduled p b x y w t → Scheduled p b y z c u →
    (t < u ∨ (t = u ∧ tag rank x w < tag rank y c)) →
    idx x y w t < idx y z c u

/-- Labels before consecutive events, with value at N the final vector.
These assumptions only require a valid upper-bound evolution that uses the
offers when scheduled. -/
structure Run (s : Schedule E p b) (f : ℕ → V → ℝ) : Prop where
  low : ∀ i, i ≤ s.N → ∀ v, d v ≤ f i v
  mono : ∀ i j, i ≤ j → j ≤ s.N → ∀ v, f j v ≤ f i v
  fire : ∀ x y w t, E x y w → Scheduled p b x y w t →
    f (s.idx x y w t+1) y ≤ f (s.idx x y w t) x+w

inductive Route (a : V → ℝ) : V → Prop
  | start {x} : a x = d x → Route a x
  | step {x y w} : Route a x → E x y w → d y = d x+w → Good p d b x y w → Route a y

variable {E p d b} {s : Schedule E p b} {f : ℕ → V → ℝ}

theorem settles (pos : Nonneg E) (r : Run E p d b s f) {x : V}
    (path : Route E p d b (f 0) x) :
    f s.N x = d x ∧ ∀ y w t, E x y w → Scheduled p b x y w t → Window (d x) w t →
      f (s.idx x y w t) x = d x := by
  induction path with
  | @start x h =>
    have early (i) (hi : i ≤ s.N) := le_antisymm ((r.mono 0 i (Nat.zero_le _) hi x).trans_eq h)
      (r.low _ hi x)
    exact ⟨early _ le_rfl,fun _ _ _ a g _ => early _ (s.existsAt _ _ _ _ a g).le⟩
  | @step x y w _ e tight g ih =>
    obtain ⟨t,a,h⟩ := can_send (pos _ _ _ e) tight g
    have l := r.fire _ _ _ _ e a
    rw [ih.2 _ _ _ e a h,← tight] at l
    have early (i) (hi : i ≤ s.N) (lt : s.idx x y w t < i) :=
      le_antisymm ((r.mono _ _ lt hi y).trans l) (r.low _ hi y)
    refine ⟨early _ le_rfl (s.existsAt _ _ _ _ e a),?_⟩
    intro z c u arc v k
    have ht := ordered (rank:=s.rank) tight h k (fun eq => s.zero _ _ (eq ▸ e))
    exact early _ (s.existsAt _ _ _ _ arc v).le (s.incident _ _ _ _ _ _ _ e arc a v ht)

theorem exact (pos : Nonneg E) (r : Run E p d b s f)
    (all : ∀ x, Route E p d b (f 0) x) : f s.N = d :=
  funext fun x => (settles pos r (all x)).1

/-- One unconditional relaxation transfers an exact value across an
arbitrary tight exception, regardless of prediction quality. -/
theorem bridge {next : V → ℝ} (pos : Nonneg E) (r : Run E p d b s f)
    (low : ∀ y, d y ≤ next y) (relax : ∀ x y w, E x y w → next y ≤ f s.N x+w)
    {x y w} (path : Route E p d b (f 0) x) (arc : E x y w)
    (tight : d y = d x+w) : next y = d y := by
  apply le_antisymm _ (low y)
  have := relax x y w arc
  rwa [(settles pos r path).1,← tight] at this

/-- A single genuine relaxation preserves both semantic inequalities. -/
theorem one {x y : V} {w : ℝ} {a c : V → ℝ}
    (safe : d y ≤ d x+w) (low : ∀ v, d v ≤ a v)
    (hit : c y = min (a y) (a x+w)) (other : ∀ z, z ≠ y → c z = a z) :
    (∀ v, d v ≤ c v ∧ c v ≤ a v) ∧ c y ≤ a x+w := by
  refine ⟨?_,by rw [hit]; exact min_le_right _ _⟩
  intro v
  by_cases e : v = y
  · rw [e,hit]
    exact ⟨le_min (low _) (safe.trans (by linarith [low x])),min_le_left _ _⟩
  rw [other v e]
  exact ⟨low _,le_rfl⟩

#print axioms settles
#print axioms exact
#print axioms bridge
#print axioms one
end
end CycleSSSP.Appointments
