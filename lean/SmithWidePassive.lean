import SmithWideSupport

/-! A passive family is allowed when the central column over heavy
leaves has dimension at most one, or the selected leaf is already full. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

def ThinColumn (X : I → Bit → Bit → K) :=
  ∃ v : Bit → K, v ≠ 0 ∧ ∀ i, v 0 * X i 0 1 + v 1 * X i 1 1 = 0

def Leaves (o : L) (c : I → (L → Bit) → K) :=
  ∀ j, o ≠ j → Rows (transpose (panel o j c)) ∨ ThinColumn (panel o j c)

theorem thin_of_one [Subsingleton I] (X : I → Bit → Bit → K) : ThinColumn X := by
  rcases isEmpty_or_nonempty I with h|hj
  · exact ⟨![1,0],by intro h; simpa using congrFun h 0,fun i => isEmptyElim i⟩
  obtain ⟨j⟩ := hj
  by_cases h : X j 0 1 = 0
  · refine ⟨![1,0],by intro h; simpa using congrFun h 0,fun i => ?_⟩
    rw [Subsingleton.elim i j]
    simp [h]
  refine ⟨![X j 1 1,-X j 0 1],?_,fun i => ?_⟩
  · intro he
    exact h (by simpa using congrFun he 1)
  rw [Subsingleton.elim i j]
  simp
  ring

theorem leaf_full {X : I → Bit → Bit → K} (hr : Rows X) (hw : ThinColumn X)
    (hh : ∃ i a, X i a 1 ≠ 0) : Rows (transpose X) := by
  intro u hu
  by_contra! hz
  obtain ⟨v,hv,he⟩ := hw
  obtain ⟨i,b,hb⟩ := hr v hv
  obtain ⟨j,a,ha⟩ := hh
  have h0 : u 0 ≠ 0 := by
    intro h0
    have := hz j a
    simp only [transpose,h0,zero_mul,zero_add] at this
    have h1 := (mul_eq_zero.mp this).resolve_right ha
    apply hu
    ext k
    fin_cases k <;> simp [h0,h1]
  apply hb
  have ht : v 0 * X i 0 0 + v 1 * X i 1 0 = 0 := by
    apply (mul_eq_zero.mp (show u 0 * (v 0 * X i 0 0 + v 1 * X i 1 0) = 0 from ?_)).resolve_left h0
    unfold transpose at hz
    linear_combination v 0 * hz i 0 + v 1 * hz i 1 - u 1 * he i
  fin_cases b
  · exact ht
  exact he i

theorem central_column (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1) (hj : o ≠ j) :
    ∃ i a, panel o j c i a 1 ≠ 0 := by
  have hh : ∑ l ∈ univ.erase o, (p l).w 0 < 1 := by
    rw [← show _ = _ from ht]
    linarith only [ho,bit_total (p o)]
  obtain ⟨i,e,hi,he⟩ := Skew.face h (fun _ => 1) (fun _ => (block_identity _).adapted) _ hh
  rw [← record hj _ (fun _ _ => rfl) (fun k hk => he k (mem_erase.mp hk).2),
    he j (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)] at hi
  refine ⟨i,e o,?_⟩
  simpa [value,Matrix.one_apply] using hi

theorem passive_pairs (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : ∀ l, 0 < (p l).w 0) (hl : Leaves o c) : PairsAt c o (p o) := by
  intro j hj
  have hr := row h ht ho hj (hp j)
  refine live_stable ho hr ?_ (corner h ht hj)
  rcases hl j hj with h'|h'
  · exact h'
  exact leaf_full hr h' (central_column h ht ho hj)

variable [Fintype I]

theorem passive (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : ∀ l, 0 < (p l).w 0) (hl : Leaves o c)
    (hq : ∀ i, 0 < (q o).w i) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) :=
  product ht ho (by intro i; fin_cases i; exact hp o; exact (hp o).trans_le ho)
    (passive_pairs h ht ho hp hl) hq hs

#print axioms thin_of_one
#print axioms leaf_full
#print axioms passive_pairs
#print axioms passive
end
end SmithMixed.Flag.Joint.Wide
