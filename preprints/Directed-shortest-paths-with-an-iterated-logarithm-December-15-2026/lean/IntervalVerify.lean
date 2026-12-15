import CycleTransfer
import IntervalFilter

namespace CycleSSSP.Interval
noncomputable section
variable {V : Type}
section
variable {E : Graph V} {P Q D F : Labels V} {l : V → ℝ}
variable {A B C e w a W : ℝ}

theorem empty (nn : Nonneg E) (start : ∀ x z, P x z → A ≤ z) :
    Solves E P A (fun _ _ => False) := by
  refine ⟨by simp,?_,by simp⟩
  intro x z w h
  have b : A ≤ z := by
    clear h
    induction w with
    | start s => exact start _ _ s
    | step _ edge ih => linarith [nn _ _ _ edge]
  exact False.elim (not_lt.mpr b h)

/-- A unit cell has no internal dependency, including the case of equality
with its right endpoint, since the right endpoint is excluded. -/
theorem unit (pos : 0 < a) (floor : ∀ x y w, E x y w → a ≤ w)
    (old : Solves E P A D) (p : Pending E P D Q B)
    (single : ∀ x c z, Q x c → Q x z → c = z)
    (ab : A ≤ B) (small : B ≤ A+a) :
    Solves E P B (fun x z => D x z ∨ Q x z) := by
  have nn : Nonneg E := fun x y w h => pos.le.trans (floor _ _ _ h)
  refine advance (U := Free D) nn ab old p ?_ (fun _ h => h) ?_
  · intro x z w _
    cases w with
    | start s => exact (p.fromEdge _ _ s).1
    | step _ edge => exact edge.2.2
  · refine ⟨fun _ _ h => ⟨.start h,(p.fromEdge _ _ h).2.2⟩,?_,single⟩
    intro x z w h
    cases w with
    | start s => exact ⟨_,s,le_rfl⟩
    | @step u v z w q edge =>
      have t : A ≤ z := by
        clear h edge
        induction q with
        | start s => exact (pending_path old p s).2
        | step _ e ih => linarith [nn _ _ _ e.1]
      linarith [floor _ _ _ edge.1]

end

/-- Seed minima, component transfers, estimates and the membership test
are trace inputs. No shortest-distance oracle is a constructor. -/
inductive Run (a : ℝ) : Graph V → Labels V → ℝ → Labels V → Prop
  | init {E : Graph V} {P : Labels V} {A : ℝ} (start : ∀ x z, P x z → A ≤ z) : Run a E P A (fun _ _ => False)
  | cell {E P A B D Q} (before : Run a E P A D) (p : Pending E P D Q B)
      (single : ∀ x c z, Q x c → Q x z → c = z) (ab : A ≤ B) (small : B ≤ A+a) :
      Run a E P B (fun x z => D x z ∨ Q x z)
  | trim {E P A B D} (le : A ≤ B)
      (enough : ∀ x z, Walk E P x z → z < B → ∃ t, Walk E P x t ∧ t < A ∧ t ≤ z)
      (sub : Run a E P A D) : Run a E P B D
  | component {E : Graph V} {P B D Q F} (S : V → Prop)
      (closed : ∀ x y w, E x y w → S y → S x)
      (left : Run a (Inside E S) (Restrict P S) B D)
      (pass : Pending E P D Q B)
      (right : Run a (Inside E (fun v => ¬ S v)) Q B F) :
      Run a E P B (fun v z => D v z ∨ F v z)
  | filter {E P A C D l e W} (i : ℕ)
      (est : Estimate E P C e l) (width : e ≤ W) (large : 2*a ≤ W)
      (start : ∀ x z, P x z → A ≤ z) (span : C ≤ A+i*a)
      (sub : Run a (Kept E l C W) P C D) : Run a E P C D
  | interval {E P A B D Q F U l e} (bound : Bounds E P A e l)
      (ab : A ≤ B) (old : Run a E P A D) (p : Pending E P D Q B)
      (members : ∀ x, Free D x → l x < B → A ≤ l x+e → U x)
      (fresh : ∀ x, U x → Free D x)
      (sub : Run a (Inside E U) Q B F) :
      Run a E P B (fun x z => D x z ∨ F x z)

variable {E : Graph V} {P D : Labels V} {a B : ℝ}
theorem executes (run : Run a E P B D) (pos : 0 < a)
    (range : ∀ x y w, E x y w → a ≤ w ∧ w ≤ 2*a) : Solves E P B D := by
  induction run with
  | init start => exact empty (fun _ _ _ h => pos.le.trans (range _ _ _ h).1) start
  | cell _ p s ab small ih =>
    exact unit pos (fun _ _ _ h => (range _ _ _ h).1) (ih range) p s ab small
  | trim le enough _ ih =>
    have h := ih range
    refine ⟨?_,?_,h.unique⟩
    · intro x z m
      exact ⟨(h.attains _ _ m).1,(h.attains _ _ m).2.trans_le le⟩
    · intro x z w l
      obtain ⟨t,p,k,b⟩ := enough _ _ w l
      obtain ⟨y,m,e⟩ := h.covers _ _ p k
      exact ⟨_,m,e.trans b⟩
  | component S closed _ p _ ih jh =>
    exact topo (fun x y w e => pos.le.trans (range x y w e).1) closed
      (ih (fun _ _ _ e => range _ _ _ e.1)) p (jh (fun _ _ _ e => range _ _ _ e.1))
  | filter i est width large start span _ ih =>
    have sub := ih (fun _ _ _ h => range _ _ _ h.1)
    have dom := dominate pos est width
      (fun x y w h => ⟨(range x y w h).1, (range x y w h).2.trans large⟩) start span
    refine ⟨?_,?_,sub.unique⟩
    · intro x z m
      obtain ⟨w,h⟩ := sub.attains _ _ m
      refine ⟨?_,h⟩
      clear h m
      induction w with
      | start s => exact .start s
      | step _ edge jh => exact .step jh edge.1
    · intro x z p b
      obtain ⟨t,w,l⟩ := dom _ _ p b
      obtain ⟨r,m,j⟩ := sub.covers _ _ w (l.trans_lt b)
      exact ⟨_,m,j.trans l⟩
  | interval bound ab _ p members fresh _ ih jh =>
    exact window (fun _ _ _ h => pos.le.trans (range _ _ _ h).1) bound ab (ih range)
      p members fresh (jh (fun _ _ _ h => range _ _ _ h.1))

theorem exact_at_finish (run : Run a E P B D) (pos : 0 < a)
    (range : ∀ x y w, E x y w → a ≤ w ∧ w ≤ 2*a) :
    ∀ x z, D x z ↔ Best E P B x z := fun _ _ => correct (executes run pos range)

#print axioms empty
#print axioms unit
#print axioms executes
#print axioms exact_at_finish
end
end CycleSSSP.Interval
