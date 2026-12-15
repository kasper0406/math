import MergeWaves
namespace CycleSSSP.Merge
noncomputable section
variable {V R : Type} {E : Graph V} {G : Graph R} {d U f : V → ℝ}
  {D a : R → ℝ} {root : R → V} {owner : V → R} {off : V → ℝ}
  {heavy sent : R → Prop} {time : R → ℕ} {r : V → ℕ}

def Seeds (D : R → ℝ) (x : R) (z : ℝ) := z = D x

theorem reached (m : Metric E d U r) (s : Trees E G d U D root owner off)
    {x z} (w : Walk G (Seeds D) x z) : d (root x) ≤ z := by
  induction w with
  | @start y u h =>
    change u = D y at h
    exact (m.lower _).trans_eq ((s.baseline _).symm.trans h.symm)
  | @step p q v c _ e ih =>
    obtain ⟨u,b,g,h,l⟩ := s.source p q c e
    have q' := s.route u
    rw [h] at q'
    linarith [m.edge _ _ _ g]

theorem from_walks (m : Metric E d U r) (s : Trees E G d U D root owner off)
    (w : Waves G D a heavy sent time)
    (offer : ∀ x, Walk G (Seeds D) x (a x)) :
    Trial E d U (Lift owner off a) :=
  projected s w (fun x => reached m s (offer x))

/-- If a light vertex adopts an internal offer, closure makes its
witness exact with respect to the new labels even if the tail changed. -/
theorem accepted {C : R → Prop} {old new : R → ℝ} {y : R} (member : C y)
    (drop : ∀ x, C x → new x ≤ old x)
    (closed : ∀ x z c, C x → C z → G x z c → new z ≤ new x+c)
    (prior : old y < D y)
    (path : ∃ x c, C x ∧ G x y c ∧ old x+c = new y) :
    ∃ x c, G x y c ∧ new x+c = new y ∧ new y < D y := by
  obtain ⟨x,c,h,e,l⟩ := path
  exact ⟨x,c,e,le_antisymm (by linarith [drop _ h]) (closed _ _ _ h member e),
    (drop _ member).trans_lt prior⟩

theorem postscan {v b : V → ℝ} (mid : ∀ x, v x ≤ f x)
    (last : Relax E d v b) : Relax E d f b := by
  constructor
  · intro x
    exact ⟨(last.1 x).1, (last.1 x).2.trans (mid x)⟩
  · intro x y w e
    exact (last.2 x y w e).trans (by linarith [mid x])

/-- Every improving event is paid for by a genuinely competitive
original edge, even if its tail's provisional label is inaccurate. -/
theorem profitable {x y : V} {b c : ℝ} (upper : d x ≤ c)
    (event : c+b < U y) : d x+b < U y := by linarith

/-- Slack at the next gate can block both the shortcut and an early
alternative, even though a later exact offer would cross it. -/
theorem gate {x w e : ℝ} (pos : 0 < e) :
    x+w < x+w+e ∧ x+w+e ≤ x+w+2*e ∧
    x+w+2*e < x+w+4*e := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms reached
#print axioms from_walks
#print axioms accepted
#print axioms postscan
#print axioms profitable
#print axioms gate
end
end CycleSSSP.Merge
