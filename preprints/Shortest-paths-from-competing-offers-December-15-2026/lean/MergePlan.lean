import CycleBase
namespace CycleSSSP.Merge
noncomputable section
variable {V : Type} (E : Graph V) (d U f : V → ℝ)

/-- The only heads retaining a strict violation already have a different
strictly improving offer, computed with the final values of its parents. -/
def Competition := ∀ x y w, E x y w → f x+w < f y →
  ∃ z b, E z y b ∧ f z+b = f y ∧ f y < U y

structure Trial : Prop where
  low : ∀ x, d x ≤ f x
  high : ∀ x, f x ≤ U x
  clash : Competition E U f

/-- Topologically rank tight arcs after zero-component contraction. -/
structure Metric (r : V → ℕ) : Prop where
  lower : ∀ x, d x ≤ U x
  edge : ∀ x y w, E x y w → d y ≤ d x+w
  parent : ∀ y, d y < U y → ∃ x w, E x y w ∧ d x+w = d y
  earlier : ∀ x y w, E x y w → d x+w = d y → r x < r y

/-- A vertex can take one optimal parent from an earlier round.
Otherwise all competitive parents must be optimal and ready this round. -/
def Plan (stage : V → ℕ) :=
  ∀ y, d y < U y →
    (∃ x w, E x y w ∧ d x+w = d y ∧ stage x < stage y) ∨
    (∀ x w, E x y w → d x+w < U y → d x+w = d y ∧ stage x ≤ stage y)

def Relax (next : V → ℝ) :=
  (∀ x, d x ≤ next x ∧ next x ≤ f x) ∧
  (∀ x y w, E x y w → next y ≤ f x+w)

variable {E d U f} {r stage : V → ℕ} {a b : V → ℝ} {j : ℕ}

theorem collision (t : Trial E d a f) (small : ∀ x, a x ≤ U x)
    {x y w} (e : E x y w) (h : f x+w < f y) :
    ∃ z b, E z y b ∧ f z+b = f y ∧ d z+b < U y ∧ d x+w < U y := by
  obtain ⟨z,c,g,q,l⟩ := t.clash x y w e h
  exact ⟨z,c,g,q,by linarith [small y,t.low z],by linarith [small y,t.low x]⟩

def Ready (E : Graph V) (d : V → ℝ) (stage : V → ℕ) (j : ℕ) (a : V → ℝ) :=
  ∀ x y w, E x y w → stage x < j → a y ≤ d x+w

theorem protected_value (m : Metric E d U r) (plan : Plan E d U stage)
    (t : Trial E d a f) (before : ∀ x, a x ≤ U x)
    (ready : Ready E d stage j a) :
    ∀ x, stage x ≤ j → f x = d x := by
  suffices ∀ k : ℕ, ∀ x, r x = k → stage x ≤ j → f x = d x from
    fun x => this (r x) x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y ky sy
    apply le_antisymm _ (t.low y)
    by_contra! fail
    have low : d y < U y := fail.trans_le ((t.high y).trans (before y))
    rcases plan y low with ⟨x,w,e,p,l⟩|clean
    · exact fail.not_ge (((t.high y).trans (ready x y w e (l.trans_le sy))).trans_eq p)
    have recover (x w) (e : E x y w) (l : d x+w < U y) : f x+w = d y := by
      obtain ⟨p,h⟩ := clean x w e l
      have g := m.earlier x y w e p
      rw [ih (r x) (g.trans_eq ky) x rfl (h.trans sy),p]
    obtain ⟨x,w,e,p⟩ := m.parent _ low
    have q := recover x w e (p.trans_lt low)
    obtain ⟨z,c,a',b',u,_⟩ := collision t before e (q.trans_lt fail)
    exact fail.ne (by linarith [recover z c a' u])

theorem next_ready (m : Metric E d U r) (plan : Plan E d U stage)
    (t : Trial E d a f) (before : ∀ x, a x ≤ U x)
    (ready : Ready E d stage j a) (q : Relax E d f b) :
    Ready E d stage (j+1) b ∧ ∀ x, b x ≤ U x := by
  constructor
  · intro x y w e g
    have h := q.2 _ _ _ e
    rwa [protected_value m plan t before ready x (by omega)] at h
  · exact fun x => (q.1 x).2.trans ((t.high x).trans (before x))

inductive History (E : Graph V) (d U : V → ℝ) : ℕ → (V → ℝ) → Prop
  | initial : History E d U 0 U
  | step {k a f b} : History E d U k a → Trial E d a f → Relax E d f b →
      History E d U (k+1) b

theorem exact_at (m : Metric E d U r) (plan : Plan E d U stage)
    (hist : History E d U j a) (t : Trial E d a f) :
    ∀ x, stage x ≤ j → f x = d x := by
  have inv : Ready E d stage j a ∧ ∀ x, a x ≤ U x := by
    clear t
    induction hist with
    | initial => exact ⟨fun x y w e l => by omega,fun x => le_rfl⟩
    | step _ u q ih => exact next_ready m plan u ih.2 ih.1 q
  exact protected_value m plan t inv.2 inv.1

theorem all_tight (m : Metric E d U r) (t : Trial E d U f)
    (promise : ∀ x y w, E x y w → d y < U y → d x+w < U y → d x+w = d y) :
    f = d := by
  have p : Plan E d U (fun _ => 0) := by
    intro y h
    exact Or.inr fun x w e l => ⟨promise _ _ _ e h l,le_rfl⟩
  exact funext fun x => exact_at m p .initial t x le_rfl

theorem verified (m : Metric E d U r) (t : Trial E d a f)
    (before : ∀ x, a x ≤ U x)
    (ok : ∀ x y w, E x y w → f y ≤ f x+w) :
    f = d := by
  suffices ∀ k : ℕ, ∀ y, r y = k → f y = d y from funext fun y => this _ y rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y ky
    apply le_antisymm _ (t.low y)
    by_contra! l
    obtain ⟨x,w,e,p⟩ := m.parent y (l.trans_le ((t.high y).trans (before y)))
    have a' := ih _ ((m.earlier _ _ _ e p).trans_eq ky) x rfl
    linarith [ok x y w e]

#print axioms collision
#print axioms protected_value
#print axioms next_ready
#print axioms exact_at
#print axioms all_tight
#print axioms verified
end
end CycleSSSP.Merge
