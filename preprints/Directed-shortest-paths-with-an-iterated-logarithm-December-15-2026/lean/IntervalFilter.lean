import CycleCut
import IntervalEstimate

namespace CycleSSSP.Interval
noncomputable section
variable {V : Type} {E : Graph V} {P Q D F : Labels V} {l : V → ℝ}
variable {u v : V} {A B C e w c z W : ℝ} {U : V → Prop}

/-- Retain only finite endpoints and short jumps in both directions. -/
def Kept (E : Graph V) (l : V → ℝ) (C W : ℝ) (x y : V) (r : ℝ) :=
  E x y r ∧ l x < C ∧ l y < C ∧ l x ≤ l y+W ∧ l y ≤ l x+W

theorem error (est : Estimate E P C e l) (d : Best E P C v c) :
    l v ≤ c ∧ c ≤ l v+e := by
  have h := feasible est d.1
  obtain ⟨z,p,t⟩ := est.witness _ (h.trans_lt d.2.1)
  exact ⟨h,(d.2.2 z p).trans t⟩

theorem prefix_best (nn : Nonneg E) (p : Walk E P u c) (edge : E u v w)
    (best : Best E P C v (c+w)) : Best E P C u c := by
  refine ⟨p,by linarith [nn _ _ _ edge,best.2.1],?_⟩
  intro z r
  linarith [best.2.2 _ (.step r edge)]

theorem error_order (est : Estimate E P C e l) (edge : E u v w) :
    c - l u ≤ (c+w) - l v := by
  linarith [est.step _ _ _ edge]

theorem survive (nn : Nonneg E) (est : Estimate E P C e l)
    (width : e ≤ W) (bound : ∀ x y r, E x y r → r ≤ W)
    (d : Best E P C v c) : Walk (Kept E l C W) P v c := by
  obtain ⟨p,h⟩ := d
  induction p with
  | start s => exact .start s
  | @step u v z w p edge ih =>
    have prev := prefix_best nn p edge ⟨.step p edge,h⟩
    obtain ⟨lo,hi⟩ := error est (show Best E P C v (z+w) from ⟨.step p edge,h⟩)
    have lz := feasible est p
    have le := nn _ _ _ edge
    exact .step (ih prev.2) ⟨edge,lz.trans_lt prev.2.1,lo.trans_lt h.1,
      by linarith,by linarith [est.step _ _ _ edge,bound _ _ _ edge]⟩

/-- Deletion preserves the full answer relation, including missing answers. -/
theorem prune (nn : Nonneg E) (est : Estimate E P C e l)
    (width : e ≤ W) (bound : ∀ x y r, E x y r → r ≤ W)
    (sol : Solves E P C D) : Solves (Kept E l C W) P C D := by
  refine ⟨fun _ _ h => ⟨survive nn est width bound ((correct sol).mp h),
     (sol.attains _ _ h).2⟩,?_,sol.unique⟩
  intro x z p b
  suffices orig : Walk E P x z from sol.covers _ _ orig b
  clear b
  induction p with
  | start h => exact .start h
  | step _ edge ih => exact .step ih edge.1

def Dominates (E K : Graph V) (P : Labels V) (C : ℝ) :=
  ∀ x z, Walk E P x z → z < C → Upper K P x z

/-- If the last arc is discarded, a witness for its head is already
cheaper by at least one unit. This avoids any minimum-existence hypothesis. -/
theorem dominate {a : ℝ} {i : ℕ} (pos : 0 < a) (est : Estimate E P C e l)
    (width : e ≤ W) (range : ∀ x y r, E x y r → a ≤ r ∧ r ≤ W)
    (start : ∀ x z, P x z → A ≤ z) (span : C ≤ A+i*a) :
    Dominates E (Kept E l C W) P C := by
  intro v c p b
  have budget := b.trans_le span
  clear span
  induction i generalizing v c with
  | zero =>
    have low : A ≤ c := by
      clear b budget
      induction p with
      | start s => exact start _ _ s
      | step _ edge ih => linarith [(range _ _ _ edge).1]
    simp at budget
    linarith
  | succ i ih =>
    push_cast at budget
    cases p with
    | start s => exact ⟨_,.start s,le_rfl⟩
    | @step u v z w q edge =>
      obtain ⟨floor,ceil⟩ := range _ _ _ edge
      have lo := feasible est q
      have hi := est.step _ _ _ edge
      by_cases good : l u ≤ l v+W
      · obtain ⟨d,m,t⟩ := ih _ _ q (by linarith) (by linarith)
        exact ⟨_,.step m ⟨edge,by linarith,by linarith,good,by linarith⟩,by linarith⟩
      · obtain ⟨d,m,t⟩ := est.witness v (by linarith)
        obtain ⟨r,o,s⟩ := ih _ _ m (by linarith) (by linarith)
        exact ⟨r,o,by linarith⟩

def Bounds (K : Graph V) (P : Labels V) (A e : ℝ) (l : V → ℝ) :=
  (∀ x z, Walk K P x z → l x ≤ z) ∧ (∀ x, l x+e < A → Upper K P x (l x+e))

theorem after_filter (est : Estimate E P C e l)
    (dom : Dominates E (Kept E l C W) P C) (ac : A ≤ C) (nonneg : 0 ≤ e) :
    Bounds (Kept E l C W) P A e l := by
  constructor
  · intro x z p
    apply feasible est
    induction p with
    | start s => exact .start s
    | step _ edge ih => exact .step ih edge.1
  · intro x h
    obtain ⟨d,p,le⟩ := est.witness x (by linarith)
    obtain ⟨t,m,j⟩ := dom _ _ p (by linarith)
    exact ⟨_,m,j.trans le⟩

/-- Admit every free vertex whose estimated interval intersects the window. -/
theorem window (nn : Nonneg E) (est : Bounds E P A e l)
    (ab : A ≤ B) (old : Solves E P A D)
    (pending : Pending E P D Q B)
    (members : ∀ x, Free D x → l x < B → A ≤ l x+e → U x)
    (fresh : ∀ x, U x → Free D x)
    (sub : Solves (Inside E U) Q B F) :
    Solves E P B (fun x z => D x z ∨ F x z) := by
  refine advance nn ab old pending ?_ fresh sub
  intro x z w lt
  have f : Free D x := by
    cases w with
    | start h => exact (pending.fromEdge _ _ h).1
    | step _ edge => exact edge.2.2
  have below := (est.1 _ _ (extend_path old pending w)).trans_lt lt
  refine members x f below ?_
  by_contra! h
  obtain ⟨d,p,le⟩ := est.2 x h
  obtain ⟨y,r,_⟩ := old.covers _ _ p (le.trans_lt h)
  exact f ⟨y,r⟩

theorem cells (sz : e ≤ W) (first : c ≤ z) (last : z < c+W)
    (lo : z ≤ w) (hi : w ≤ z+e) :
    (c ≤ w ∧ w < c+W) ∨ (c+W ≤ w ∧ w < c+W+W) := by
  rcases lt_or_ge w (c+W) with a|a
  · exact Or.inl ⟨first.trans lo,a⟩
  · exact Or.inr ⟨a,by linarith⟩

#print axioms error
#print axioms prefix_best
#print axioms error_order
#print axioms survive
#print axioms prune
#print axioms dominate
#print axioms after_filter
#print axioms window
#print axioms cells
end
end CycleSSSP.Interval
