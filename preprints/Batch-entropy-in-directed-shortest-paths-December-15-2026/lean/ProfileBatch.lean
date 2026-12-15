import IntervalStrips

/-! A trace of exact batches. The two thresholds can differ by a
different amount at every vertex. No order of the true distances or
bound on the number of batches appears in the hypotheses. -/
namespace CycleSSSP.Profiles
open Strips
noncomputable section
variable {V : Type} {E : Graph V} {P D Q : Labels V} {l p : V → ℝ}
variable {t z : ℝ} {v : V} {r : V → ℕ}

def Optimal (E : Graph V) (P : Labels V) (v : V) (z : ℝ) :=
  Walk E P v z ∧ ∀ x, Walk E P v x → z ≤ x

def Safe (E : Graph V) (P D : Labels V) :=
  ∀ v z, D v z → Optimal E P v z

structure Plan (E : Graph V) (l p : V → ℝ) (r : V → ℕ) : Prop where
  low : Feasible E l
  wide : ∀ x, l x < p x
  slope : Feasible E p
  order : ∀ x y w, E x y w → l x+w < p y → r x < r y

structure Pivot (E : Graph V) (P D : Labels V) (l : V → ℝ) (t : ℝ) : Prop where
  min : ∀ x c, Free D x → Offer E P D x c → l x+t ≤ c
  attains : ∃ x, Free D x ∧ Offer E P D x (l x+t)

def Seen (E : Graph V) (P D Q : Labels V) (r : V → ℕ) (x : V) (c : ℝ) :=
  Offer E P D x c ∨ ∃ u z w, Q u z ∧ E u x w ∧ r u < r x ∧ c = z+w

/-- Q contains only the fresh assignments. Each ready head accepts its
best offer. This rule allows an arbitrary number of updates to its key. -/
structure Batch (E : Graph V) (P D Q : Labels V) (p : V → ℝ) (r : V → ℕ) (t : ℝ) : Prop where
  accept : ∀ v z, Q v z → Free D v ∧ Seen E P D Q r v z ∧ z < p v+t
  cover : ∀ v z, Free D v → Seen E P D Q r v z → z < p v+t → ∃ y, Q v y ∧ y ≤ z
  unique : ∀ v z y, Q v z → Q v y → z = y

theorem offered (s : Safe E P D) (o : Offer E P D v z) : Walk E P v z := by
  rcases o with h|⟨u,x,w,m,e,rfl⟩
  · exact .start h
  · exact .step (s _ _ m).1 e

/-- The suffix after the last settled vertex cannot cost less in reduced
units than the cheapest pending offer. -/
theorem lower (s : Safe E P D) (feas : Feasible E l) (pivot : Pivot E P D l t)
    (w : Walk E P v z) (free : Free D v) : l v+t ≤ z := by
  induction w with
  | start h => exact pivot.min _ _ free (Or.inl h)
  | @step u v x a prev edge ih =>
    by_cases h : Free D u
    · linarith [ih h,feas _ _ _ edge]
    · unfold Free at h
      obtain ⟨y,m⟩ := not_not.mp h
      have k := pivot.min _ _ free (show Offer E P D v (y+a) from Or.inr ⟨u,y,a,m,edge,rfl⟩)
      linarith [(s _ _ m).2 _ prev]

theorem forward (s : Safe E P D) (plan : Plan E l p r) (pivot : Pivot E P D l t)
    {x y : V} {w c : ℝ} (m : Walk E P x c) (h : Free D x)
    (edge : E x y w) (qualifies : c+w < p y+t) : r x < r y ∧ c < p x+t := by
  have b := lower s plan.low pivot m h
  exact ⟨plan.order _ _ _ edge (by linarith),by linarith [plan.slope _ _ _ edge]⟩

/-- Sound paths are obtained by following the decreasing ranks of new
offers. No minimum-existence assumption is used. -/
theorem witness (s : Safe E P D) (pass : Batch E P D Q p r t) (q : Q v z) :
    Walk E P v z := by
  generalize he : r v = i
  induction i using Nat.strong_induction_on generalizing v z with
  | h i ih =>
    rcases (pass.accept _ _ q).2.1 with h|⟨u,c,w,m,e,b,rfl⟩
    · exact offered s h
    · exact .step (ih (r u) (by omega) m rfl) e

/-- All qualifying walks are covered, even when the head initially had
no tentative value and even for a sparse sequence of activations. -/
theorem coverage (s : Safe E P D) (plan : Plan E l p r) (pivot : Pivot E P D l t)
    (pass : Batch E P D Q p r t) (w : Walk E P v z) (free : Free D v)
    (h : z < p v+t) : ∃ y, Q v y ∧ y ≤ z := by
  induction w with
  | start q => exact pass.cover _ _ free (Or.inl (Or.inl q)) h
  | @step u v x a prev edge ih =>
    by_cases f : Free D u
    · obtain ⟨b,lt⟩ := forward s plan pivot prev f edge h
      obtain ⟨y,m,j⟩ := ih f lt
      have seen : Seen E P D Q r v (y+a) := Or.inr ⟨u,y,a,m,edge,b,rfl⟩
      obtain ⟨z,k,d⟩ := pass.cover _ _ free seen (by linarith)
      exact ⟨_,k,by linarith⟩
    · unfold Free at f
      obtain ⟨y,m⟩ := not_not.mp f
      have j := (s _ _ m).2 _ prev
      have seen : Seen E P D Q r v (y+a) := Or.inl (Or.inr ⟨u,y,a,m,edge,rfl⟩)
      obtain ⟨z,k,d⟩ := pass.cover _ _ free seen (by linarith)
      exact ⟨_,k,by linarith⟩

theorem exact_batch (s : Safe E P D) (plan : Plan E l p r) (pivot : Pivot E P D l t)
    (pass : Batch E P D Q p r t) :
    Q v z ↔ Free D v ∧ Optimal E P v z ∧ z < p v+t := by
  constructor
  · intro q
    obtain ⟨f,_,h⟩ := pass.accept _ _ q
    refine ⟨f,⟨witness s pass q,?_⟩,h⟩
    intro x w
    by_cases a : x < p v+t
    · obtain ⟨y,m,b⟩ := coverage s plan pivot pass w f a
      exact (pass.unique _ _ _ q m).le.trans b
    · linarith
  · rintro ⟨f,⟨w,j⟩,b⟩
    obtain ⟨y,m,h⟩ := coverage s plan pivot pass w f b
    exact (le_antisymm h (j _ (witness s pass m))) ▸ m

theorem progress (s : Safe E P D) (plan : Plan E l p r) (pivot : Pivot E P D l t)
    (pass : Batch E P D Q p r t) :
    ∃ x, Q x (l x+t) := by
  obtain ⟨x,f,o⟩ := pivot.attains
  exact ⟨x,(exact_batch s plan pivot pass).mpr
    ⟨f,⟨offered s o,fun _ w => lower s plan.low pivot w f⟩,by linarith [plan.wide x]⟩⟩

inductive Trace (E : Graph V) (P : Labels V) (l p : V → ℝ) (r : V → ℕ) :
    Labels V → Prop
  | start : Trace E P l p r (fun _ _ => False)
  | add {A B t} : Trace E P l p r A → Pivot E P A l t → Batch E P A B p r t →
      Trace E P l p r (fun x z => A x z ∨ B x z)

theorem safe (plan : Plan E l p r) (run : Trace E P l p r D) : Safe E P D := by
  induction run with
  | start => exact fun _ _ h => False.elim h
  | add _ pivot pass ih =>
    rintro x z (h|h)
    · exact ih _ _ h
    · exact ((exact_batch ih plan pivot pass).mp h).2.1

theorem exact_finished (plan : Plan E l p r) (run : Trace E P l p r D)
    (empty : ∀ x z, Free D x → ¬Offer E P D x z) :
    D v z ↔ Optimal E P v z := by
  have s := safe plan run
  have reach (x y) (m : Walk E P x y) : ∃ c, D x c := by
    induction m with
    | start h => exact by_contradiction fun free => empty _ _ free (Or.inl h)
    | step _ e ih =>
      obtain ⟨c,d⟩ := ih
      exact by_contradiction fun free => empty _ _ free (Or.inr ⟨_,_,_,d,e,rfl⟩)
  refine ⟨s _ _,?_⟩
  rintro ⟨w,j⟩
  obtain ⟨c,m⟩ := reach _ _ w
  have h := s _ _ m
  exact (le_antisymm (h.2 _ w) (j _ h.1)) ▸ m

#print axioms offered
#print axioms lower
#print axioms forward
#print axioms witness
#print axioms coverage
#print axioms exact_batch
#print axioms progress
#print axioms safe
#print axioms exact_finished
end
end CycleSSSP.Profiles
