import PredictBase

/- The mathematical specification of one pass through the acyclic graph
of candidate intervals. It also permits singleton slots at individual vertices. -/
namespace CycleSSSP.Prediction
noncomputable section
variable {V S : Type} (E : Graph V) (P : Labels V) (atV : S → V)
    (I F : Labels S)

def Covered (x : V) (z : ℝ) := ∃ i, atV i = x ∧ I i z
def Result (x : V) (z : ℝ) := Least (Covered atV F) x z

def InSlot (j : S) (z : ℝ) := I j z ∧
  (P (atV j) z ∨ ∃ i t w, F i t ∧ E (atV i) (atV j) w ∧ z = t+w)

structure Scan (rank : S → ℕ) : Prop where
  forward : ∀ i j t w, I i t → E (atV i) (atV j) w → I j (t+w) → rank i < rank j
  takeBest : ∀ i t, F i t → Least (InSlot E P atV I F) i t
  keep : ∀ i t, InSlot E P atV I F i t → Beats F i t
  extractMin : ∀ i t, F i t → Beats (Result atV F) (atV i) t

variable {E P atV I F} {rank : S → ℕ}

theorem real_walk (s : Scan E P atV I F rank) (i : S) (t : ℝ) (m : F i t) :
    Walk E P (atV i) t := by
  suffices ∀ n : ℕ, ∀ j c, rank j < n → F j c → Walk E P (atV j) c from
    this (rank i+1) i t (by omega) m
  intro n
  induction n with
  | zero => intro j c h; omega
  | succ n ih =>
    intro j c h f
    obtain ⟨hit,beg|⟨k,z,w,r,e,rfl⟩⟩ := (s.takeBest _ _ f).1
    · exact .start beg
    · have lt := s.forward k j z w (s.takeBest _ _ r).1.1 e hit
      exact .step (ih k z (by omega) r) e

theorem scan_valid (s : Scan E P atV I F rank) :
    Checked E P (Result atV F) (Covered atV I) := by
  constructor
  · intro x z r
    obtain ⟨i,rfl,m⟩ := r.1
    exact real_walk s _ _ m
  · intro x z t a b
    exact le_antisymm (a.2 _ b.1) (b.2 _ a.1)
  · rintro x z o ⟨j,rfl,h⟩
    have offer : InSlot E P atV I F j z := by
      refine ⟨h,?_⟩
      rcases o.1 with a|⟨y,c,w,l,e,rfl⟩
      · exact Or.inl a
      · obtain ⟨i,rfl,t⟩ := l.1
        exact Or.inr ⟨i,c,w,t,e,rfl⟩
    obtain ⟨c,m,l⟩ := s.keep j z offer
    obtain ⟨t,d,b⟩ := s.extractMin j c m
    exact ⟨t,d,b.trans l⟩

theorem scan_complete (nn : Nonneg E) (s : Scan E P atV I F rank)
    (hit : ∀ x t, Least (Walk E P) x t → Covered atV I x t)
    (existsMin : (∃ x z, Gap E P (Result atV F) x z) →
      ∃ x z, First E P (Result atV F) x z) (v : V) (z : ℝ) :
    Result atV F v z ↔ Least (Walk E P) v z := by
  refine finished nn (scan_valid s) ?_
  intro x t gap
  obtain ⟨y,c,g⟩ := existsMin ⟨x,t,gap⟩
  obtain ⟨best,miss⟩ := first_exact nn (scan_valid s) g
  exact miss (hit y c best)

/-- Strict increase of the adjusted left endpoint. A singleton head is
also allowed if its adjusted incoming cost is strictly positive. -/
theorem rank_interval {x y t w b u v : ℝ} (tail : x ≤ t)
    (head : t+w < y+b) (sep : v+b ≤ u+w) : x-u < y-v := by
  linarith

theorem rank_point {x y t w u v : ℝ} (tail : x ≤ t)
    (head : t+w = y) (sep : v < u+w) : x-u < y-v := by
  linarith

#print axioms real_walk
#print axioms scan_valid
#print axioms scan_complete
#print axioms rank_interval
#print axioms rank_point
end
end CycleSSSP.Prediction
