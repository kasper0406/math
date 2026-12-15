import CycleBase

namespace CycleSSSP.RelayScreen
noncomputable section
variable {V : Type} (E : Graph V) (P Q : Labels V) (U : V → ℝ)

/-- Q keeps a real improving offer for every violated head, including
the possibility of replacing several violations by their minimum. -/
structure Launch : Prop where
  old : ∀ x, Walk E P x (U x)
  seed : ∀ v c, P v c → U v ≤ c
  valid : ∀ y t, Q y t → t < U y ∧ ∃ x w, E x y w ∧ U x+w = t
  cover : ∀ x y w, E x y w → U x+w < U y → ∃ t, Q y t ∧ t ≤ U x+w

inductive Guard : V → ℝ → Prop
  | start {x z} : Q x z → z < U x → Guard x z
  | step {x y z w} : Guard x z → E x y w → z+w < U y → Guard y (z+w)

variable {E P Q U} {v : V} {c : ℝ}

/-- After the last covered prefix the suffix stays strictly below U. -/
theorem split (a : Launch E P Q U) (path : Walk E P v c) :
    U v ≤ c ∨ ∃ z, Guard E Q U v z ∧ z ≤ c := by
  induction path with
  | start s => exact Or.inl (a.seed _ _ s)
  | @step x y p w _ e ih =>
    by_cases h : U y ≤ p+w
    · exact Or.inl h
    right
    rcases ih with g|⟨z,r,l⟩
    · obtain ⟨t,tq,lt⟩ := a.cover _ _ _ e (by linarith)
      exact ⟨t,.start tq (a.valid _ _ tq).1,by linarith⟩
    · exact ⟨_,.step r e (by linarith),by linarith⟩

theorem restore {F : Graph V} (a : Launch E P Q U) (sub : ∀ x y w, F x y w → E x y w)
    (path : Walk F Q v c) : Walk E P v c := by
  induction path with
  | start s =>
    obtain ⟨x,w,e,h⟩ := (a.valid _ _ s).2
    exact h ▸ Walk.step (a.old x) e
  | step _ e ih => exact .step ih (sub _ _ _ e)

def Lower (E : Graph V) (Q : Labels V) (L : V → ℝ) :=
  ∀ v c, Walk E Q v c → L v ≤ c

def Filter (E : Graph V) (U L : V → ℝ) : Graph V :=
  fun x y w => E x y w ∧ L x+w < U y

variable {L : V → ℝ}

theorem tighten {B : V → ℝ} (low : Lower E Q L)
    (starts : ∀ x z, Q x z → B x ≤ z)
    (step : ∀ x y w, E x y w → B y ≤ L x+w) :
    Lower E Q B := by
  intro x z r
  cases r with
  | start s => exact starts _ _ s
  | step p e => linarith [step _ _ _ e,low _ _ p]

theorem retain (l : Lower E Q L) (path : Guard E Q U v c) :
    Walk E Q v c ∧ Walk (Filter E U L) Q v c := by
  induction path with
  | start s _ => exact ⟨.start s,.start s⟩
  | step _ e b ih =>
    exact ⟨.step ih.1 e,.step ih.2 ⟨e,by linarith [l _ _ ih.1]⟩⟩

/-- A direct specification of exact distances, including vertices that
have only the incumbent as a candidate after filtering. -/
theorem exact_reduction (a : Launch E P Q U) (l : Lower E Q L) :
    (Walk E P v c ∧ ∀ z, Walk E P v z → c ≤ z) ↔
      Least (fun x z => z = U x ∨ Walk (Filter E U L) Q x z) v c := by
  have sound (z : ℝ) (s : z = U v ∨ Walk (Filter E U L) Q v z) : Walk E P v z := by
    rcases s with rfl|p
    · exact a.old _
    · exact restore a (fun _ _ _ e => e.1) p
  constructor
  · rintro ⟨r,h⟩
    refine ⟨?_,fun z hz => h z (sound z hz)⟩
    rcases split a r with m|⟨z,g,b⟩
    · exact Or.inl (le_antisymm (h _ (a.old v)) m)
    · have p := (retain l g).2
      have eq := le_antisymm (h _ (sound _ (Or.inr p))) b
      exact Or.inr (eq.symm ▸ p)
  · rintro ⟨r,h⟩
    refine ⟨sound _ r,?_⟩
    intro z p
    rcases split a p with m|⟨t,g,b⟩
    · exact (h _ (Or.inl rfl)).trans m
    · exact (h _ (Or.inr (retain l g).2)).trans b

#print axioms split
#print axioms restore
#print axioms tighten
#print axioms retain
#print axioms exact_reduction
end
end CycleSSSP.RelayScreen
