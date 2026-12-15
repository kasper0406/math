import Mathlib.Logic.Relation

/- Cycle tests may keep an arbitrary reachability-preserving representation
of the permanent DAG on the endpoints of every remaining query edge. -/
namespace CycleSSSP.Kernel

abbrev Arcs (V : Type) := V → V → Prop
variable {V : Type} {F G U : Arcs V} {T : V → Prop} {x y : V}

inductive Route (R : Arcs V) : V → V → Prop
  | one {x y : V} : R x y → Route R x y
  | cons {x y z : V} : R x y → Route R y z → Route R x z

def Acyclic (R : Arcs V) := ∀ v, ¬ Route R v v
def Join (F U : Arcs V) : Arcs V := fun x y => F x y ∨ U x y

theorem append_route (p : Route F x y) {z : V} (q : Route F y z) : Route F x z := by
  induction p with
  | one e => exact .cons e q
  | cons e _ ih => exact .cons e (ih q)

theorem left_route (p : Route F x y) : Route (Join F U) x y := by
  induction p with
  | one e => exact .one (Or.inl e)
  | cons e _ ih => exact .cons (Or.inl e) ih

/-- Cut just before the first undecided edge. -/
theorem split (p : Route (Join F U) x y) : Route F x y ∨
    ∃ a b, (x = a ∨ Route F x a) ∧ U a b ∧ (b = y ∨ Route (Join F U) b y) := by
  induction p with
  | one e =>
    rcases e with f|u
    · exact Or.inl (.one f)
    · exact Or.inr ⟨_,_,Or.inl rfl,u,Or.inl rfl⟩
  | cons e tail ih =>
    rcases e with f|u
    · rcases ih with g|⟨a,b,rfl|r,u,t⟩
      · exact Or.inl (.cons f g)
      · exact Or.inr ⟨_,_,Or.inr (.one f),u,t⟩
      · exact Or.inr ⟨_,_,Or.inr (.cons f r),u,t⟩
    · exact Or.inr ⟨_,_,Or.inl rfl,u,Or.inr tail⟩

theorem terminal_cycle (ac : Acyclic F) (term : ∀ a b, U a b → T a ∧ T b)
    (p : Route (Join F U) x x) : ∃ a, T a ∧ Route (Join F U) a a := by
  rcases split p with f|⟨a,b,h,u,t⟩
  · exact (ac _ f).elim
  refine ⟨a,(term _ _ u).1,?_⟩
  have r : Route (Join F U) a x := by
    rcases t with rfl|q
    · exact .one (Or.inr u)
    · exact .cons (Or.inr u) q
  rcases h with rfl|f
  · exact r
  · exact append_route r (left_route f)

/-- A fixed prefix is carried until the next boundary vertex, so no
agreement on interior vertices is required. -/
theorem transfer (term : ∀ a b, U a b → T a ∧ T b)
    (pres : ∀ a b, T a → T b → Route F a b → Route G a b)
    (p : Route (Join F U) x y) (ty : T y) :
    ∀ a, T a → (a = x ∨ Route F a x) → Route (Join G U) a y := by
  have extend {a b d} (e : F b d) (r : a = b ∨ Route F a b) : Route F a d := by
    rcases r with rfl|f
    · exact .one e
    · exact append_route f (.one e)
  induction p with
  | one e =>
    intro a ta r
    rcases e with f|u
    · exact left_route (pres _ _ ta ty (extend f r))
    · have h : Route (Join G U) _ _ := .one (Or.inr u)
      rcases r with rfl|q
      · exact h
      · exact append_route (left_route (pres _ _ ta (term _ _ u).1 q)) h
  | cons e _ ih =>
    intro a ta r
    rcases e with f|u
    · exact ih ty _ ta (Or.inr (extend f r))
    · have h : Route (Join G U) _ _ := .cons (Or.inr u) (ih ty _ (term _ _ u).2 (Or.inl rfl))
      rcases r with rfl|q
      · exact h
      · exact append_route (left_route (pres _ _ ta (term _ _ u).1 q)) h

theorem tests_agree (fa : Acyclic F) (ga : Acyclic G)
    (term : ∀ a b, U a b → T a ∧ T b)
    (pres : ∀ a b, T a → T b → (Route F a b ↔ Route G a b)) :
    Acyclic (Join F U) ↔ Acyclic (Join G U) := by
  constructor
  · intro ac x p
    obtain ⟨v,t,r⟩ := terminal_cycle ga term p
    exact ac v (transfer term (fun a b u w => (pres a b u w).mpr) r t v t (Or.inl rfl))
  · intro ac x p
    obtain ⟨v,t,r⟩ := terminal_cycle fa term p
    exact ac v (transfer term (fun a b u w => (pres a b u w).mp) r t v t (Or.inl rfl))

#print axioms append_route
#print axioms left_route
#print axioms split
#print axioms terminal_cycle
#print axioms transfer
#print axioms tests_agree
end CycleSSSP.Kernel
