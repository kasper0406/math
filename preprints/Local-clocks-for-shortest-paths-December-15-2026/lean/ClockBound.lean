import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-! Deadlines for exact shortest paths. The list stores only nonempty levels.
The map from levels to their members is external to this list. -/
namespace AlarmSSSP
noncomputable section

structure Band where
  width : ℝ
  due : ℝ

/-- t is the global lower clock. a and p are the preceding width and deadline. -/
def Good (t a p : ℝ) : List Band → Prop
  | [] => True
  | b::bs => 0 < b.width ∧ 2*a ≤ b.width ∧ t ≤ b.due ∧ p ≤ b.due ∧
    b.due ≤ t+b.width ∧ Good t b.width b.due bs

def refresh (T a : ℝ) : List Band → List Band
  | [] => []
  | b::bs => if b.due ≤ T+a then
    ⟨b.width, T+b.width⟩ :: refresh T b.width bs else b::bs

theorem skip {bs : List Band} {t T a p : ℝ}
    (ok : Good t a p bs) (le : t ≤ T) (hi : T ≤ p) : Good T a p bs := by
  induction bs generalizing a p with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨wp,wh,y,z,q,rest⟩ := ok
    exact ⟨wp,wh,hi.trans z,z,by linarith,ih rest (hi.trans z)⟩

theorem refresh_ok {bs : List Band} {t T a p : ℝ}
    (ok : Good t a p bs) (le : t ≤ T) (lo : 0 ≤ a) :
    Good T a (T+a) (refresh T a bs) := by
  induction bs generalizing a p with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨wp,wh,y,z,q,rest⟩ := ok
    rw [refresh]
    split
    · exact ⟨wp,wh,by dsimp; linarith,by dsimp; linarith,le_rfl,ih rest wp.le⟩
    · next no =>
      have high : T ≤ b.due := by linarith
      exact ⟨wp,wh,high,by linarith,by linarith,skip rest le high⟩

def Change (b c : Band) :=
  b.width = c.width ∧ (c.due = b.due ∨ 2*b.due+b.width ≤ 2*c.due)

theorem refresh_work {bs : List Band} {t T a p : ℝ} (ok : Good t a p bs) :
    List.Forall₂ Change bs (refresh T a bs) := by
  induction bs generalizing a p with
  | nil => exact .nil
  | cons b bs ih =>
    rw [refresh]
    obtain ⟨_,wh,_,_,_,rest⟩ := ok
    split
    · exact .cons ⟨rfl,Or.inr (by dsimp; linarith)⟩ (ih rest)
    · suffices ∀ xs : List Band, List.Forall₂ Change xs xs from this _
      intro xs
      induction xs with
      | nil => exact .nil
      | cons b bs rec => exact .cons ⟨rfl,Or.inl rfl⟩ rec

theorem after_tick {bs : List Band} {t : ℝ} {b : Band}
    (ok : Good t 0 t (b::bs)) :
    let T := b.due+b.width
    t < T ∧ Good T 0 T (refresh T 0 (b::bs)) ∧
      List.Forall₂ Change (b::bs) (refresh T 0 (b::bs)) := by
  have pos := ok.1
  have low := ok.2.2.1
  have inc : t < b.due+b.width := by linarith
  exact ⟨inc,by simpa using refresh_ok ok inc.le le_rfl, refresh_work ok⟩

theorem all_later {bs : List Band} {t a p : ℝ} (ok : Good t a p bs) (pos : 0 ≤ a) :
    ∀ b ∈ bs, a ≤ b.width ∧ p ≤ b.due := by
  induction bs generalizing a p with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨wp,wh,_,z,_,rest⟩ := ok
    intro b mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨by linarith,z⟩
    · obtain ⟨u,v⟩ := ih rest wp.le b m
      exact ⟨by linarith,z.trans v⟩

theorem before_key {bs : List Band} {t key : ℝ} {b c : Band}
    (ok : Good t 0 t (b::bs)) (mem : c ∈ b::bs)
    (openKey : c.due+2*c.width < key) : b.due+b.width < key := by
  obtain ⟨wp,_,_,_,_,rest⟩ := ok
  rcases List.mem_cons.mp mem with rfl|m
  · linarith
  · obtain ⟨u,v⟩ := all_later rest wp.le c m
    linarith

theorem erase_head {t a p : ℝ} {b : Band} {bs : List Band} (ok : Good t a p (b::bs)) :
    Good t a p bs := by
  obtain ⟨_,h,_,le,_,rest⟩ := ok
  cases bs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨pos,sep,low,ord,hi,g⟩ := rest
    exact ⟨pos,by linarith,low,le.trans ord,hi,g⟩

theorem insert_head {t a p w : ℝ} {bs : List Band} (ok : Good t a p bs)
    (lo : t ≤ p) (hi : p ≤ t+a) (pos : 0 < w) (lower : 2*a ≤ w)
    (upper : ∀ b ∈ bs, 2*w ≤ b.width) : Good t a p (⟨w,p⟩::bs) := by
  refine ⟨pos,lower,lo,le_rfl,by dsimp; linarith,?_⟩
  cases bs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨wp,_,h,d,q,rest⟩ := ok
    exact ⟨wp,upper _ (by simp),h,d,q,rest⟩

#print axioms after_tick
#print axioms before_key
#print axioms erase_head
#print axioms insert_head
end
end AlarmSSSP
