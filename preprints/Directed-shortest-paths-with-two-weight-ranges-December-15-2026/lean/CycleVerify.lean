import CycleTransfer
import CyclePass
namespace CycleSSSP
noncomputable section
variable {V : Type}

/-- The trace is indexed by the graph, seeds, cutoff and returned labels.
The primitive queue and scan operations, construction of the DFS partition,
and verification of shortened horizons are external. -/
inductive Execution (a : ℝ) : Graph V → Labels V → ℝ → Labels V → Prop
  | terminal {E : Graph V} {P D : Labels V} {A B} {i : ℕ}
      (start : ∀ x z, P x z → A ≤ z) (r : Scans E P B i D)
      (span : B ≤ A+((i : ℝ)+1)*a) (single : ∀ x c z, D x c → D x z → c = z) :
      Execution a E P B D
  | trim {E P A B D} (le : A ≤ B)
      (enough : ∀ x z, Walk E P x z → z < B → ∃ t, Walk E P x t ∧ t < A ∧ t ≤ z)
      (sub : Execution a E P A D) : Execution a E P B D
  | component {E : Graph V} {P B D Q F} (S : V → Prop)
      (closed : ∀ x y w, E x y w → S y → S x)
      (left : Execution a (Inside E S) (Restrict P S) B D)
      (pass : Pending E P D Q B)
      (right : Execution a (Inside E (fun v => ¬ S v)) Q B F) :
      Execution a E P B (fun v z => D v z ∨ F v z)
  | mark {E P B D Q F} (H : V → Prop)
      (first : Execution a (Stop E H) P B D)
      (record : ∀ x z, Q x z → Carry E D a x z)
      (place : ∀ x z, H x → D x z → ∃ t, Q x (min z t))
      (second : Execution a E Q B F) :
      Execution a E P B (Least (fun v z => D v z ∨ F v z))
  | slab {E P A B D Q F} (k : ℕ) (order : A ≤ B) (bound : B ≤ A+(k : ℝ)*a)
      (before : Execution a E P A D)
      (pass : Pending E P D Q B)
      (localRun : Execution a (Inside E (Zone E Q D k)) Q B F) :
      Execution a E P B (fun v z => D v z ∨ F v z)

variable {E : Graph V} {P D : Labels V} {B a : ℝ}
theorem executes (run : Execution a E P B D) (pos : 0 < a)
    (range : ∀ x y w, E x y w → a ≤ w ∧ w ≤ 2*a) : Solves E P B D := by
  induction run with
  | terminal start r span single =>
    exact finish_scans pos (fun _ _ _ e => (range _ _ _ e).1) start r span single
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
  | mark H _ record place _ ih jh =>
    have d := ih (fun _ _ _ e => range _ _ _ e.1)
    exact restart (fun x y w e => pos.le.trans (range x y w e).1) d
      (make_sweep d (fun x y w e => (range x y w e).2) record place) (jh range)
  | slab k order bound _ p _ ih jh =>
    exact solve_slab (ih range) p pos (fun x y w e => (range x y w e).1) bound order
      (jh (fun _ _ _ e => range _ _ _ e.1))

theorem exact_at_finish (run : Execution a E P B D) (pos : 0 < a)
    (range : ∀ x y w, E x y w → a ≤ w ∧ w ≤ 2*a) :
    ∀ x z, D x z ↔ Best E P B x z := fun _ _ => correct (executes run pos range)

#print axioms executes
#print axioms exact_at_finish
end
end CycleSSSP
