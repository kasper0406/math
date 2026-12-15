import ZoneBranch

namespace CycleSSSP.Branch
noncomputable section
variable {V : Type} {E F : Graph V} {D : V → ℝ} {C C' : V → Prop}
    {A H H' S P X : Labels V} {v : V} {t : ℝ}

/-- The new median may have no improving alternative of its own.
Replay all earlier sends up to the old cuts for every new stop. -/
theorem replay (r : Routed E F D C A H)
    (more : ∀ x, C x → C' x) (keep : ∀ x u, H x u → H' x u)
    (fresh : ∀ x u, C' x → ¬ C x → Walk (Stop F C) A x u → Below H' x u)
    (one : Routed E F D C' S H') :
    Routed E F D C' (fun x z => A x z ∨ S x z) H' := by
  have split (x u) (w : Walk (Stop F C') (fun a z => A a z ∨ S a z) x u) :
      Walk (Stop F C) A x u ∨ Walk (Stop F C') S x u := by
    induction w with
    | start a => exact a.imp Walk.start Walk.start
    | @step p q z b _ e ih =>
      exact ih.imp (fun a => .step a ⟨e.1,fun c => e.2 (more p c)⟩) (fun a => .step a e)
  constructor
  · intro x u w c
    rcases split x u w with a|a
    · by_cases b : C x
      · obtain ⟨z,h,tz⟩ := r.stop _ _ a b
        exact ⟨z,keep _ _ h,tz⟩
      exact fresh _ _ c b a
    exact one.stop _ _ a c
  · intro x u w c
    rcases split x u w with a|a
    · exact r.pass _ _ a (fun b => c (more x b))
    exact one.pass _ _ a c

/-- Only one minimum per vertex needs to be stored. -/
theorem reduce {G : Graph V} (min : ∀ x u, A x u → Below S x u)
    (w : Walk G A v t) : Below (Walk G S) v t := by
  induction w with
  | start a =>
    obtain ⟨z,p,h⟩ := min _ _ a
    exact ⟨z,.start p,h⟩
  | step _ e ih =>
    obtain ⟨z,p,h⟩ := ih
    exact ⟨_,.step p e,by linarith⟩

theorem aggregate (r : Routed E F D C S H) (min : ∀ x u, A x u → Below S x u) :
    Routed E F D C A H := by
  constructor
  · intro x u w c
    obtain ⟨z,p,h⟩ := reduce min w
    obtain ⟨y,a,b⟩ := r.stop _ _ p c
    exact ⟨y,a,b.trans h⟩
  · intro x u w c f
    obtain ⟨z,p,h⟩ := reduce min w
    exact r.pass _ _ p c (easier f h)

theorem upper_walk (sub : ∀ x y w, F x y w → E x y w)
    (init : ∀ x z, A x z → Upper E P x z) (w : Walk F A v t) :
    Upper E P v t := by
  induction w with
  | start a => exact init _ _ a
  | step _ e ih =>
    obtain ⟨z,p,h⟩ := ih
    exact ⟨_,.step p (sub _ _ _ e),by linarith⟩

/-- The witness for an installation need not itself be optimal. -/
theorem charged (sub : ∀ x y w, F x y w → E x y w)
    (init : ∀ x z, A x z → Upper E P x z) (w : Walk F A v t)
    (f : Fires E F D v t) {s} (d : Least (Walk E P) v s) : Fires E F D v s := by
  obtain ⟨z,p,h⟩ := upper_walk sub init w
  exact easier f ((d.2 _ p).trans h)

/-- Every branch is present at termination if the final contact set is paid. -/
theorem complete (r : State E F P D C A H X)
    (paid : ∀ x z, H x z → Below X x z) (w : Walk E P v t)
    (f : Fires E F D v t) : C v := by
  obtain ⟨z,p,h⟩ := cover (B := t+1) r (fun x c a _ => paid x c a) w (by linarith)
  exact Classical.byContradiction (fun b => r.pass _ _ p b (easier f h))

/-- The preferred edge maximizes U(y)-w. D may be tightened afterwards. -/
theorem two_edges {U : V → ℝ} (l : ∀ x, D x ≤ U x)
    (best : ∀ x y w, E x y w → ∃ z b, F x z b ∧ U y + b ≤ U z + w)
    (f : Fires E F D v t) :
    t < U v ∧ ∃ y w z b, E v y w ∧ ¬ F v y w ∧ F v z b ∧
      t + w < U y ∧ t + b < U z := by
  obtain ⟨a,y,w,e,g,h⟩ := f
  obtain ⟨z,b,i,j⟩ := best v y w e
  exact ⟨a.trans_le (l v),y,w,z,b,e,g,i,h.trans_le (l y),by linarith [l y]⟩

/-- A nonempty suffix of maximum thresholds is represented by a witness.
Moving an entry over a free edge needs one addition to its second field. -/
theorem prepend {a b c w z : ℝ} (cost : a + z ≤ c + b)
    (hit : t + (b+w) < a) : (t+w)+z < c := by linarith

theorem work {n m k b cuts extra installs pops rebuild sends : ℕ}
    (static : b*cuts ≤ 2*n) (added : extra ≤ installs) (active : installs ≤ k)
    (events : pops ≤ cuts + installs + extra) (blocks : rebuild ≤ 2*b*installs)
    (calls : sends ≤ n+m) :
    sends + b*pops + rebuild ≤ m + 3*n + 4*b*k := by
  have h : b*pops ≤ b*(cuts+2*k) := Nat.mul_le_mul_left b (by omega)
  have g : 2*b*installs ≤ 2*b*k := Nat.mul_le_mul_left (2*b) active
  nlinarith

#print axioms replay
#print axioms reduce
#print axioms aggregate
#print axioms upper_walk
#print axioms charged
#print axioms complete
#print axioms two_edges
#print axioms prepend
#print axioms work
end
end CycleSSSP.Branch
