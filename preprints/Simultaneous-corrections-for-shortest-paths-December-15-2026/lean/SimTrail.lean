import SimScore
namespace CycleSSSP.Front
open CycleSSSP.Prediction
noncomputable section

variable {V : Type} (E : Graph V) (P : Labels V) (r : V → ℕ) (h : V → ℝ)

def Increasing : Graph V := fun x y w => E x y w ∧
  ∀ c, Precedes r h x c y (c+w)

def Covers (T : V → Prop) (Q : Labels V) :=
  ∀ x t, Walk E P x t → T x → Beats Q x t

/-- Here F is the restricted graph and A includes the starts, old
labels and their one-edge extensions even on excluded arcs. T means
previously finalized. W is a strict lower interval of score keys. -/
structure Window (F : Graph V) (A : Labels V) (T : V → Prop) (Q W : Labels V) : Prop where
  lower : ∀ a c t, W a t → c ≤ t → W a c
  backward : ∀ a b c w, F a b w → W b (c+w) → W a c
  starts : ∀ a c, ¬T a → A a c → Beats Q a c
  check : ∀ a b c w, ¬T b → F a b w → Q a c → W b (c+w) → Beats Q b (c+w)

variable {E P r h} {T : V → Prop} {Q W : Labels V} {x : V} {t : ℝ}

theorem interval_bound (win : Window E P T Q W) (old : Covers E P T Q)
    (walk : Walk E P x t) (inside : W x t) : Beats Q x t := by
  induction walk with
  | @start a z s =>
    by_cases h : T a
    · exact old _ _ (.start s) h
    · exact win.starts _ _ h s
  | @step a b c w p e ih =>
    by_cases h : T b
    · exact old _ _ (.step p e) h
    obtain ⟨z,f,l⟩ := ih (win.backward _ _ _ _ e inside)
    have le : z+w ≤ c+w := by linarith
    obtain ⟨v,q,k⟩ := win.check _ _ _ _ h e f (win.lower _ _ _ inside le)
    exact ⟨v,q,k.trans le⟩

/-- The selected interval may change after every step. Records
accepted so far stay fixed or improve. At termination take W universal
and add all remaining vertices, even ones without a record. -/
inductive History (F : Graph V) (A : Labels V) : (V → Prop) → Labels V → Prop
  | begin (Q : Labels V) : History F A (fun _ => False) Q
  | step {T : V → Prop} {Q W : Labels V} {U : V → Prop} {R : Labels V} : History F A T Q → Window F A T Q W →
      (∀ a, U a → T a ∨ ∀ c, Walk F A a c → W a c ∨ Beats Q a c) →
      (∀ a c, Q a c → Beats R a c) → History F A U R

theorem preserve (trace : History E P T Q) : Covers E P T Q := by
  induction trace with
  | begin => exact fun _ _ _ h => h.elim
  | @step T Q W U R _ win add keep ih =>
    intro a c p mem
    have le : Beats Q a c := by
      rcases add a mem with old|fresh
      · exact ih _ _ p old
      rcases fresh c p with lt|ok
      · exact interval_bound win ih p lt
      · exact ok
    obtain ⟨z,d,l⟩ := le
    obtain ⟨v,f,k⟩ := keep _ _ d
    exact ⟨v,f,k.trans l⟩

theorem protected_path {F : Graph V} {A : Labels V}
    (real : Actual E P Q) (trace : History F A (fun _ => True) Q)
    (opt : Least (Walk E P) x t) (route : Walk F A x t) : Q x t := by
  obtain ⟨v,d,l⟩ := preserve trace _ _ route trivial
  have eq := le_antisymm l (opt.2 _ (real _ _ d))
  exact eq ▸ d

/-- A new pass starts with all one-step offers from the preceding
answers. It follows an entire compatible suffix from any such start. -/
theorem first_edge_free {F : Graph V} {A D : Labels V}
    (seeds : ∀ a c, Offer E P D a c → A a c)
    (trace : History F A (fun _ => True) Q)
    {a : V} {z w : ℝ} (d : D a z) (e : E a x w) :
    Beats Q x (z+w) :=
  preserve trace _ _ (.start (seeds _ _ (.inr ⟨a,z,w,d,e,rfl⟩))) trivial

/-- A walk using up to k exceptions to the forecast direction. -/
inductive Skips (E F : Graph V) (P : Labels V) : Nat → V → ℝ → Prop
  | start {k : Nat} {a c} : P a c → Skips E F P k a c
  | forward {k a c b w} : Skips E F P k a c → F a b w → Skips E F P k b (c+w)
  | cross {k a c b w} : Skips E F P k a c → E a b w → Skips E F P (k+1) b (c+w)

/-- After the initial pass and k repeats, any true answer with a walk
using at most k exceptions has been recovered, regardless of other paths. -/
theorem repeat_bound {F : Graph V} {A D : Nat → Labels V} {k : Nat}
    (traces : ∀ i, History F (A i) (fun _ => True) (D i))
    (seeds : ∀ i a c, P a c → A i a c)
    (send : ∀ i a b z w, D i a z → E a b w → A (i+1) b (z+w))
    (real : Actual E P (D k))
    (opt : Least (Walk E P) x t) (path : Skips E F P k x t) : D k x t := by
  have reach {j a u} (p : Skips E F P j a u) : Upper F (A j) a u := by
    induction p with
    | start s => exact ⟨_,.start (seeds _ _ _ s),le_rfl⟩
    | forward _ e ih =>
      obtain ⟨v,q,l⟩ := ih
      exact ⟨_,.step q e,add_le_add l le_rfl⟩
    | @cross i a c b w _ e ih =>
      obtain ⟨v,q,l⟩ := ih
      obtain ⟨z,d,j⟩ := preserve (traces i) _ _ q trivial
      exact ⟨_,.start (send i a b z w d e),by linarith⟩
  obtain ⟨v,q,l⟩ := reach path
  obtain ⟨z,d,j⟩ := preserve (traces k) _ _ q trivial
  have eq := le_antisymm (j.trans l) (opt.2 _ (real _ _ d))
  exact eq ▸ d

#print axioms repeat_bound
#print axioms interval_bound
#print axioms preserve
#print axioms protected_path
#print axioms first_edge_free
end
end CycleSSSP.Front
