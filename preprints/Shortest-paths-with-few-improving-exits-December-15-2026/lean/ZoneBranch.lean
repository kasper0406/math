import CycleBase
/-! Distance certificates for skipping stretches of a graph with one selected
successor. Only the implementation needs the outdegree restriction. -/
namespace CycleSSSP.Branch
noncomputable section
variable {V : Type} (E F : Graph V) (D : V → ℝ) (C : V → Prop)
  (A H : Labels V)

/-- A second row entry matters at this cost. -/
def Fires (x : V) (t : ℝ) :=
  t < D x ∧ ∃ y w, E x y w ∧ ¬ F x y w ∧ t+w < D y

def Below (S : Labels V) (x : V) (t : ℝ) := ∃ u, S x u ∧ u ≤ t

/-- A is the accumulated sends, H all contacts to date, including old keys.
Follow free edges up to and including the first installed stop. -/
structure Routed : Prop where
  stop : ∀ x t, Walk (Stop F C) A x t → C x → Below H x t
  pass : ∀ x t, Walk (Stop F C) A x t → ¬ C x → ¬ Fires E F D x t

variable {E F D C A H} {v : V} {s t : ℝ}

theorem easier (h : Fires E F D v t) (le : s ≤ t) : Fires E F D v s := by
  obtain ⟨a,y,w,e,f,b⟩ := h
  exact ⟨le.trans_lt a,y,w,e,f,by linarith⟩

theorem row_bound (h : ¬ Fires E F D v t) {y : V} {w : ℝ}
    (e : E v y w) (g : ¬ F v y w) : D v ≤ t ∨ D y ≤ t+w := by
  by_contra! p
  exact h ⟨p.1,y,w,e,g,p.2⟩

theorem lift_route {C' : V → Prop} {H' : Labels V}
    (r : Routed E F D C A H)
    (more : ∀ x, C x → C' x) (keep : ∀ x u, H x u → H' x u)
    (fresh : ∀ x, C' x → ¬ C x → ∃ u, H' x u ∧ Fires E F D x u) :
    Routed E F D C' A H' := by
  have back (x u) (w : Walk (Stop F C') A x u) : Walk (Stop F C) A x u := by
    induction w with
    | start a => exact .start a
    | @step p q z b _ e ih => exact .step ih ⟨e.1,fun c => e.2 (more p c)⟩
  constructor
  · intro x u w c
    by_cases b : C x
    · obtain ⟨z,h,tz⟩ := r.stop _ _ (back x u w) b
      exact ⟨z,keep _ _ h,tz⟩
    obtain ⟨z,h,tz⟩ := fresh x c b
    refine ⟨z,h,?_⟩
    by_contra! bad
    exact r.pass _ _ (back x u w) b (easier tz bad.le)
  · intro x u w c
    exact r.pass _ _ (back x u w) (fun b => c (more x b))

theorem append {C' : V → Prop} {H' S : Labels V}
    (r : Routed E F D C A H)
    (more : ∀ x, C x → C' x) (keep : ∀ x u, H x u → H' x u)
    (fresh : ∀ x, C' x → ¬ C x → ∃ u, H' x u ∧ Fires E F D x u)
    (one : Routed E F D C' S H') :
    Routed E F D C' (fun x z => A x z ∨ S x z) H' := by
  have old := lift_route r more keep fresh
  have split (x u) (w : Walk (Stop F C') (fun a z => A a z ∨ S a z) x u) :
      Walk (Stop F C') A x u ∨ Walk (Stop F C') S x u := by
    induction w with
    | start a => exact a.imp Walk.start Walk.start
    | step _ e ih => exact ih.imp (fun p => .step p e) (fun p => .step p e)
  constructor
  · intro x u w c
    exact (split x u w).elim (fun p => old.stop x u p c) (fun p => one.stop x u p c)
  · intro x u w c
    exact (split x u w).elim (fun p => old.pass x u p c) (fun p => one.pass x u p c)

variable (E F : Graph V) (P : Labels V) (D : V → ℝ) (C : V → Prop) (A H X : Labels V)

/-- X records expanded rows. A snapshot is taken between complete rows. -/
structure State : Prop extends Routed E F D C A H where
  sub : ∀ x y w, F x y w → E x y w
  nonneg : Nonneg E
  init : ∀ x t, P x t → D x ≤ t
  seed : ∀ x, A x (D x)
  row : ∀ x y w, E x y w → A y (D x+w)
  expand : ∀ x y w u, E x y w → X x u → A y (u+w)
  real : ∀ x u, A x u → Upper E P x u
  contact : ∀ x u, H x u → Upper E P x u

def Paid (B : ℝ) := ∀ x t, H x t → t < B → Below X x t
variable {E F P D C A H X} {B : ℝ}

theorem cover (r : State E F P D C A H X) (p : Paid H X B)
    (w : Walk E P v t) (lt : t < B) :
    Below (Walk (Stop F C) A) v t := by
  induction w with
  | start a => exact ⟨_,.start (r.seed _), r.init _ _ a⟩
  | @step x y z b _ e ih =>
    obtain ⟨u,m,h⟩ := ih (by linarith [r.nonneg _ _ _ e])
    by_cases c : C x
    · obtain ⟨a,i,j⟩ := r.stop _ _ m c
      obtain ⟨k,q,g⟩ := p _ _ i (by linarith [r.nonneg _ _ _ e])
      exact ⟨_,.start (r.expand _ _ _ k e q),by linarith⟩
    by_cases f : F x y b
    · exact ⟨_,.step m ⟨f,c⟩,by linarith⟩
    rcases row_bound (r.pass _ _ m c) e f with a|a
    · exact ⟨_,.start (r.row _ _ _ e),by linarith⟩
    · exact ⟨_,.start (r.seed _),by linarith⟩

theorem pop_exact (r : State E F P D C A H X) (p : Paid H X t)
    (key : H v t) (cut : C v) (new : ∀ u, X v u → t ≤ u) :
    Least (Walk E P) v t := by
  have low (z) (w : Walk E P v z) : t ≤ z := by
    by_contra! l
    obtain ⟨u,m,h⟩ := cover r p w l
    obtain ⟨a,i,j⟩ := r.stop _ _ m cut
    obtain ⟨k,q,g⟩ := p _ _ i (by linarith)
    linarith [new _ q]
  obtain ⟨z,w,h⟩ := r.contact _ _ key
  exact ⟨(le_antisymm h (low z w)) ▸ w,low⟩

theorem finish (r : State E F P D C A H X)
    (paid : ∀ x z, H x z → Below X x z) :
    Least (Walk F A) v t ↔ Least (Walk E P) v t := by
  have reach (x z) (w : Walk F A x z) : Upper E P x z := by
    induction w with
    | start i => exact r.real _ _ i
    | step _ e ih =>
      obtain ⟨u,a,h⟩ := ih
      exact ⟨_,.step a (r.sub _ _ _ e),by linarith⟩
  have good (z) (w : Walk E P v z) : Below (Walk F A) v z := by
    obtain ⟨u,i,h⟩ := cover (B := z+1) r (fun x c a _ => paid x c a) w (by linarith)
    exact ⟨u,unstop i,h⟩
  constructor
  · rintro ⟨i,m⟩
    have low (z) (w : Walk E P v z) : t ≤ z := by
      obtain ⟨u,a,h⟩ := good z w
      exact (m _ a).trans h
    obtain ⟨z,a,h⟩ := reach _ _ i
    exact ⟨(le_antisymm h (low z a)) ▸ a, low⟩
  · rintro ⟨i,m⟩
    have low (z) (w : Walk F A v z) : t ≤ z := by
      obtain ⟨u,a,h⟩ := reach _ _ w
      exact (m _ a).trans h
    obtain ⟨z,a,h⟩ := good t i
    exact ⟨(le_antisymm h (low z a)) ▸ a,low⟩

#print axioms easier
#print axioms row_bound
#print axioms lift_route
#print axioms append
#print axioms cover
#print axioms pop_exact
#print axioms finish
end
end CycleSSSP.Branch
