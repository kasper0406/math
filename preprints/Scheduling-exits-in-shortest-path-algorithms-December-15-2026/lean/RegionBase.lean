import CycleBase

/-! A region may contain both local arcs and exits. Exits can lead
back to the same region. H marks the tails already sent. -/
namespace CycleSSSP.Region
noncomputable section
variable {V : Type} (L X : Graph V) (P : Labels V)

def Full : Graph V := fun x y w => L x y w ∨ X x y w

/-- Entries I are original walk costs. Every transmitted exit has
supplied an entry at least as good as any original prefix using it. -/
structure State (H : V → Prop) (I : Labels V) : Prop where
  valid : ∀ x z, I x z → Walk (Full L X) P x z
  initial : ∀ x z, P x z → Upper L I x z
  sent : ∀ x y w z, H x → X x y w → Walk (Full L X) P x z → Upper L I y (z+w)

def Offer (H : V → Prop) (I : Labels V) (x : V) (t : ℝ) :=
  ∃ y c w, ¬ H x ∧ Walk L I x c ∧ X x y w ∧ t = c+w

def Opt (x : V) (c : ℝ) := Least (Walk (Full L X) P) x c
def Known (I : Labels V) (x : V) (c : ℝ) := Least (Walk L I) x c

variable {L X P} {I : Labels V} {H : V → Prop} {x y : V} {c t w : ℝ}

theorem init : State L X P (fun _ => False) P :=
  ⟨fun _ _ h => .start h,fun _ _ h => ⟨_,.start h,le_rfl⟩,by simp⟩

theorem sound (s : State L X P H I) (q : Walk L I x c) : Walk (Full L X) P x c := by
  induction q with
  | start h => exact s.valid _ _ h
  | step _ e ih => exact .step ih (Or.inl e)

/-- First unsent exit on an arbitrary walk. -/
theorem first (nn : Nonneg (Full L X)) (s : State L X P H I)
    (q : Walk (Full L X) P x c) :
    Upper L I x c ∨ ∃ u k, Offer L X H I u k ∧ k ≤ c := by
  induction q with
  | start h => exact Or.inl (s.initial _ _ h)
  | @step u v z a prev edge ih =>
    rcases ih with ⟨p,h,b⟩|⟨j,k,o,b⟩
    · rcases edge with l|e
      · exact Or.inl ⟨_,.step h l,by linarith⟩
      by_cases marked : H u
      · exact Or.inl (s.sent _ _ _ _ marked e prev)
      exact Or.inr ⟨_,_,⟨v,p,a,marked,h,e,rfl⟩,by linarith⟩
    · exact Or.inr ⟨j,k,o,by linarith [nn _ _ _ edge]⟩

theorem prior (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ u k, Offer L X H I u k → t ≤ k)
    (q : Walk (Full L X) P x c) (lt : c < t) : Upper L I x c := by
  rcases first nn s q with h|⟨u,k,o,b⟩
  · exact h
  · exact False.elim (lt.not_ge ((low _ _ o).trans b))

theorem settle (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ u k, Offer L X H I u k → t ≤ k)
    (h : Known L I x c) (le : c ≤ t) : Opt L X P x c := by
  refine ⟨sound s h.1,?_⟩
  intro z q
  by_contra! no
  obtain ⟨p,b,r⟩ := prior nn s low q (no.trans_le le)
  exact no.not_ge ((h.2 _ b).trans r)

/-- Strict inequality is essential when a tied entry is still in flight. -/
theorem ready (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ u k, Offer L X H I u k → t ≤ k)
    (h : Opt L X P x c) (lt : c < t) : Known L I x c := by
  obtain ⟨p,b,r⟩ := prior nn s low h.1 lt
  exact ⟨(le_antisymm r (h.2 _ (sound s b))) ▸ b,
    fun _ e => h.2 _ (sound s e)⟩

theorem deadline (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ u k, Offer L X H I u k → t ≤ k)
    (openX : ¬ H x) (q : Walk (Full L X) P x c) (e : X x y w) : t ≤ c+w := by
  rcases first nn s q with ⟨p,h,b⟩|⟨u,k,o,b⟩
  · linarith [low x (p+w) ⟨y,p,w,openX,h,e,rfl⟩]
  · linarith [low _ _ o,nn x y w (Or.inr e)]

theorem witness (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ u k, Offer L X H I u k → t ≤ k) (win : Offer L X H I x t) :
    ∃ c w, ¬ H x ∧ Known L I x c ∧ Opt L X P x c ∧ c ≤ t ∧ t = c+w ∧
      (∃ y, X x y w) ∧ ∀ y b, X x y b → w ≤ b := by
  obtain ⟨v,d,a,h,p,e,eq⟩ := win
  have kd : Known L I x d := by
    refine ⟨p,?_⟩
    intro z b
    linarith [low x (z+a) ⟨v,z,a,h,b,e,rfl⟩]
  have le : d ≤ t := by linarith [nn _ _ _ (Or.inr e)]
  refine ⟨d,a,h,kd,settle nn s low kd le,le,eq,⟨v,e⟩,?_⟩
  intro y b g
  linarith [low x (d+b) ⟨y,d,b,h,p,g,rfl⟩]

theorem finish (nn : Nonneg (Full L X)) (s : State L X P H I)
    (done : ∀ u k, ¬ Offer L X H I u k) : Known L I x c ↔ Opt L X P x c := by
  have cover (z) (q : Walk (Full L X) P x z) : Upper L I x z :=
    (first nn s q).resolve_right (by rintro ⟨u,k,h,_⟩; exact done _ _ h)
  constructor
  · rintro ⟨p,b⟩
    refine ⟨sound s p,?_⟩
    intro z q
    obtain ⟨_,m,h⟩ := cover _ q
    exact (b _ m).trans h
  · rintro ⟨p,b⟩
    obtain ⟨_,m,h⟩ := cover _ p
    exact ⟨(le_antisymm h (b _ (sound s m))) ▸ m,fun _ f => b _ (sound s f)⟩

#print axioms init
#print axioms sound
#print axioms first
#print axioms prior
#print axioms settle
#print axioms ready
#print axioms deadline
#print axioms witness
#print axioms finish
end
end CycleSSSP.Region
