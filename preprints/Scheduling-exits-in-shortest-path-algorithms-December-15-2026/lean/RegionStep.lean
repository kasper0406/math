import RegionBase

namespace CycleSSSP.Region
noncomputable section
variable {V R : Type} (L X : Graph V) (P : Labels V) (g : V → R)

def Batch (I : Labels V) (r : R) (t : ℝ) (x : V) :=
  g x = r ∧ ∃ c, Known L I x c ∧ c ≤ t

def Add (I : Labels V) (r : R) (t : ℝ) (y : V) (c : ℝ) :=
  I y c ∨ ∃ x d w, g x = r ∧ Known L I x d ∧ d ≤ t ∧ X x y w ∧ c = d+w

/-- Keeping just the minimum entry per vertex is valid. -/
structure Compress (J K : Labels V) : Prop where
  fromJ : ∀ x c, K x c → J x c
  covers : ∀ x c, J x c → ∃ z, K x z ∧ z ≤ c

variable {L X P g} {H F : V → Prop} {I J : Labels V} {t u : ℝ} {r : R} {x y : V}

theorem smaller (a : ∀ v z, I v z → ∃ y, J v y ∧ y ≤ z) {c : ℝ} (p : Upper L I x c) : Upper L J x c := by
  obtain ⟨z,h,b⟩ := p
  suffices Upper L J x z by
    obtain ⟨_,q,e⟩ := this
    exact ⟨_,q,e.trans b⟩
  clear b
  induction h with
  | start m =>
    obtain ⟨_,p,b⟩ := a _ _ m
    exact ⟨_,.start p,b⟩
  | step _ e ih =>
    obtain ⟨_,p,b⟩ := ih
    exact ⟨_,.step p e,by linarith⟩

theorem update (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ z k, Offer L X H I z k → t ≤ k)
    (mark : ∀ z, F z ↔ H z ∨ Batch L g I r t z)
    (a : Compress (Add L X g I r t) J) : State L X P F J := by
  have preserve {v : V} {z : ℝ} (p : Upper L I v z) : Upper L J v z :=
    smaller (fun x c h => a.covers x c (Or.inl h)) p
  constructor
  · intro v z h
    rcases a.fromJ v z h with q|⟨b,d,w,_,k,_,e,rfl⟩
    · exact s.valid v z q
    · exact .step (sound s k.1) (Or.inr e)
  · intro v z h
    exact preserve (s.initial v z h)
  · intro v b w c f e p
    rcases (mark v).mp f with h|⟨row,d,k,le⟩
    · exact preserve (s.sent _ _ _ _ h e p)
    have opt := settle nn s low k le
    obtain ⟨z,q,bound⟩ := a.covers b (d+w) (Or.inr ⟨v,d,w,row,k,le,e,rfl⟩)
    exact ⟨z,.start q,by linarith [opt.2 _ p]⟩

/-- An earlier visit to the same group cannot end strictly after the
start of any later witness interval. The two visits need not be adjacent. -/
theorem separated (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ z k, Offer L X H I z k → t ≤ k)
    (used : ∀ z, Batch L g I r t z → F z)
    (later : State L X P F J) (next : ∀ z k, Offer L X F J z k → u ≤ k)
    (win : Offer L X F J x u) (same : g x = r) :
    ∃ c w, Opt L X P x c ∧ t ≤ c ∧ u = c+w ∧
      (∃ v, X x v w) ∧ ∀ v b, X x v b → w ≤ b := by
  obtain ⟨c,w,h,_,o,_,e,p,q⟩ := witness nn later next win
  refine ⟨c,w,o,?_,e,p,q⟩
  by_contra! no
  exact h (used x ⟨same,c,ready nn s low o no,no.le⟩)

theorem ordered (nn : Nonneg (Full L X)) (s : State L X P H I)
    (low : ∀ z k, Offer L X H I z k → t ≤ k)
    (used : ∀ z, H z → F z) (later : State L X P F J)
    (win : Offer L X F J x u) : t ≤ u := by
  obtain ⟨v,c,w,h,p,e,rfl⟩ := win
  exact deadline nn s low (fun hx => h (used _ hx)) (sound later p) e

#print axioms smaller
#print axioms update
#print axioms separated
#print axioms ordered
end
end CycleSSSP.Region
