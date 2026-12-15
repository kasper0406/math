import Mathlib.Tactic.Linarith

namespace DelayRail
/-- Clocks on successive receiver vertices are translated so a broadcast
becomes an input at its very same translated date on the next row. -/
def Window (events : ℕ → Prop) (q b : ℕ) := ∃ t, events t ∧ q ≤ t ∧ t < q+b

/-- An eligible input at u is covered by a send at u, or by a send
waiting for the previous scan's gap. Here the row is already released. -/
def Service (events : ℕ → Prop) (b u : ℕ) :=
  events u ∨ ∃ l v, events l ∧ l < u ∧ u ≤ v ∧ v ≤ l+b ∧ events v

theorem advance {events : ℕ → Prop} {b u q B : ℕ}
    (service : Service events b u) (small : b ≤ B)
    (lo : q ≤ u) (hi : u < q+B) : Window events q B := by
  rcases service with h|⟨l,v,p,m,d,e,f⟩
  · exact ⟨_,h,lo,hi⟩
  rcases le_or_gt q l with a|a
  · exact ⟨_,p,a,by omega⟩
  · exact ⟨_,f,by omega,by omega⟩

structure Rail where
  out : ℕ → ℕ → Prop
  entry : ℕ → ℕ
  gap : ℕ → ℕ
  limit : ℕ
  strict : StrictMono entry
  first : ∀ i, i < limit → Service (out i) (gap i) (entry i)
  next : ∀ i t, i+1 < limit → entry (i+1) ≤ t → out (i+1) t → Service (out i) (gap i) t

/-- A bound on the largest period along an interval suffices.
Waiting does not accumulate as a sum of the periods. -/
theorem carries (r : Rail) (i n B : ℕ) (last : i+n < r.limit)
    (pos : 0 < B) (small : ∀ u, i ≤ u → u ≤ i+n → r.gap u ≤ B) :
    Window (r.out i) (r.entry (i+n)) B := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at *
    exact advance (r.first i last) (small i le_rfl le_rfl) le_rfl (by omega)
  | succ n ih =>
    obtain ⟨u,h,lo,hi⟩ := ih (i+1) (by omega)
      (fun z hz e => small z (by omega) (by omega))
    rw [show i+(n+1)=i+1+n by omega]
    have date : r.entry (i+1) ≤ u :=
      (r.strict.monotone (show i+1 ≤ i+1+n by omega)).trans lo
    exact advance (r.next i u (by omega) date h) (small _ le_rfl (by omega)) lo hi

theorem hits (r : Rail) (i j B : ℕ) (le : i ≤ j) (last : j < r.limit)
    (pos : 0 < B) (small : ∀ u, i ≤ u → u ≤ j → r.gap u ≤ B) :
    Window (r.out i) (r.entry j) B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact carries r i k B last pos small

theorem spacing (r : Rail) (i b : ℕ) : r.entry i + b ≤ r.entry (i+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have := r.strict (show i+b < i+(b+1) by omega)
    omega

/-- Assign an output date to an index j in an annulus of a good block.
The next aligned index is an exclusive upper bound for that date. -/
theorem assigned (r : Rail) {i j B : ℕ} (le : i ≤ j) (last : j < r.limit)
    (pos : 0 < B) (small : ∀ u, i ≤ u → u ≤ j → r.gap u ≤ B) :
    ∃ t, r.out i t ∧ r.entry j ≤ t ∧ t < r.entry (j+B) := by
  obtain ⟨t,h,l,u⟩ := hits r i j B le last pos small
  exact ⟨t,h,l,u.trans_le (spacing r j B)⟩

theorem separation (r : Rail) {j k B x y : ℕ}
    (early : x < r.entry (j+B)) (le : j+B ≤ k) (late : r.entry k ≤ y) : x < y :=
  early.trans_le ((r.strict.monotone le).trans late)

#print axioms advance
#print axioms carries
#print axioms hits
#print axioms spacing
#print axioms assigned
#print axioms separation
end DelayRail
