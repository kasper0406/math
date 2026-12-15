import RegionBase

namespace CycleSSSP.Region
noncomputable section
variable {V R : Type} (L X : Graph V) (H : V → Prop)

/-- Reverse distance to leaving, including the first exit cost. -/
def Toll (u : V) (w : ℝ) : Prop := ¬ H u ∧ ∃ v, X u v w
def Back : Graph V := fun x y c => L y x c
def Price := Walk (Back L) (Toll X H)

variable {L X H} {I : Labels V} {u : V} {z p : ℝ} {g : V → R}

theorem extend (rows : ∀ x y w, L x y w → g x = g y)
    (a : Walk L I u z) (b : Price L X H u p) :
    ∃ x, g x = g u ∧ Offer L X H I x (z+p) := by
  unfold Price at b
  induction b generalizing z with
  | start h =>
    obtain ⟨o,y,f⟩ := h
    exact ⟨_,rfl,⟨_,_,_,o,a,f,rfl⟩⟩
  | @step x y d w _ e ih =>
    change L y x w at e
    obtain ⟨v,m,h⟩ := ih (.step a e)
    exact ⟨v,m.trans (rows _ _ _ e).symm,by rwa [show z+(d+w) = z+w+d by linarith]⟩

theorem reverse_path (rows : ∀ x y w, L x y w → g x = g y)
    (a : Walk L I u z) (b : Price L X H u p) :
    ∃ v t d, g v = g u ∧ I v t ∧ Price L X H v d ∧ t+d=z+p := by
  induction a generalizing p with
  | start h => exact ⟨_,_,_,rfl,h,b,rfl⟩
  | @step x y c w _ e ih =>
    obtain ⟨v,t,d,h,q,j,m⟩ := ih (p:=p+w) (.step b e)
    exact ⟨v,t,d,h.trans (rows _ _ _ e),q,j,by linarith⟩

theorem key (rows : ∀ x y w, L x y w → g x = g y) (r : R) (k : ℝ) :
    (∃ x, g x = r ∧ Offer L X H I x k) ↔
    ∃ v c p, g v = r ∧ I v c ∧ Price L X H v p ∧ k=c+p := by
  constructor
  · rintro ⟨x,h,y,c,w,o,q,f,rfl⟩
    obtain ⟨v,t,d,m,e,b,eq⟩ :=
      reverse_path (X:=X) (H:=H) (p:=w) rows q (.start ⟨o,y,f⟩)
    exact ⟨v,t,d,m.trans h,e,b,eq.symm⟩
  · rintro ⟨v,c,p,h,a,b,rfl⟩
    obtain ⟨x,m,e⟩ := extend rows (.start a) b
    exact ⟨x,m.trans h,e⟩

#print axioms extend
#print axioms reverse_path
#print axioms key
end
end CycleSSSP.Region
