import RelayScreen
namespace CycleSSSP.RelayWrap
open RelayScreen
noncomputable section

/- Inside the old vertex set all new launches are shifted by the same cost. -/
variable {V : Type} (P : Labels V) (b : ℝ)
def Shift : Labels V := fun x z => ∃ c, P x c ∧ z = b+c

variable {P b} {E : Graph V} {x : V} {z : ℝ}
theorem forward (p : Walk E P x z) : Walk E (Shift P b) x (b+z) := by
  induction p with
  | start s => exact .start ⟨_,s,rfl⟩
  | step _ e ih =>
    rw [← add_assoc]
    exact .step ih e

theorem backward (p : Walk E (Shift P b) x z) :
    ∃ c, Walk E P x c ∧ z = b+c := by
  induction p with
  | start s =>
    obtain ⟨_,q,e⟩ := s
    exact ⟨_,.start q,e⟩
  | step _ e ih =>
    obtain ⟨_,q,h⟩ := ih
    exact ⟨_,.step q e,by rw [h,add_assoc]⟩

theorem minimum (v : V) (b : ℝ) :
    Least (Walk E P) v z ↔ Least (Walk E (Shift P b)) v (b+z) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨forward p,?_⟩
    intro u s
    obtain ⟨t,r,k⟩ := backward s
    linarith [h t r]
  · rintro ⟨p,h⟩
    obtain ⟨t,r,k⟩ := backward p
    have same : z = t := by linarith
    refine ⟨same.symm ▸ r,?_⟩
    intro u s
    linarith [h (b+u) (forward s)]

/-- The extra direct arcs cannot filter out any original arc. The path
bound is supplied separately and can come from simple paths. -/
theorem full {L : V → ℝ} {a M : ℝ} (low : Lower E (Shift P (a+M)) L)
    (room : ∀ x y w, E x y w → ∃ t, Walk E P x t ∧ a+t+w < M) :
    Filter E (fun _ => M+M) L = E := by
  funext u v w
  apply propext
  constructor
  · exact And.left
  · intro e
    obtain ⟨t,r,s⟩ := room _ _ _ e
    have a1 := low u _ (forward r)
    exact ⟨e,by linarith⟩

#print axioms forward
#print axioms backward
#print axioms minimum
#print axioms full
end
end CycleSSSP.RelayWrap
