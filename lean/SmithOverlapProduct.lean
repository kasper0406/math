import SmithOverlapChart

/-! Any number of active legs, with two unrestricted overlaps.
The identity of the scalar input on each of the other legs can vary. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

theorem mixed [Fintype I] (h : l ≠ r)
    (hs : ∀ i ∈ rest l r, Subsingleton (A i) ∨ Subsingleton (B i))
    (hp : ∀ i, 0 < (p r).w i) (hq : ∀ i, 0 < (q l).w i)
    (ht : Test t c p) (hu : Test s d q) :
    Test (fun u : I × J => (t u.1).prod (s u.2)) (Joint.times c d) (paired p q) := by
  intro M hM z b hb
  choose U V u v ha using fun i => apart_if (hM i) (z i) (i ∈ rest l r) (hs i)
  have hU (i) (hi : i ∈ rest r l) : Adapted (p i) (U i) :=
    (ha i (by rwa [rest_comm r l])).left
  have hV (i) (hi : i ∈ rest l r) : Adapted (q i) (V i) := (ha i hi).right
  have hh := offset_product hp hq (offset_rest h.symm ht U hU u 0) (offset_rest h hu V hV v b)
    (swap_adapted (hM l)) (hM r) (fun i => z l i.swap) (z r) (by
      intro i j w y he
      exact mixed_entry h (t i.1) (s j.1) (c i.1) (d j.1) M U V z u v ha b
        (hb (i.1,j.1)) i.2 j.2 w y he)
  have he : (∑ i ∈ rest l r, (paired p q i).mean (z i)) =
      ∑ i ∈ rest l r, ((p i).mean (u i) + (q i).mean (v i)) :=
    sum_congr rfl fun i hi => mean_add (p i) (q i) (u i) (v i) (ha i hi).scores
  rw [sum_rest h,he,sum_add_distrib]
  rw [rest_comm l r,prod_swap] at hh
  unfold paired
  linarith

theorem balanced [Fintype I] {T : Chart E A} {S : Chart F B}
    (h : l ≠ r) (hs : ∀ i ∈ rest l r, Subsingleton (A i) ∨ Subsingleton (B i))
    (hp : ∀ i, 0 < (p r).w i) (hq : ∀ i, 0 < (q l).w i)
    (ht : Joint.Balanced T c p) (hu : Joint.Balanced S d q) :
    Joint.Balanced (T.prod S) (Joint.times c d) (paired p q) :=
  test_iff.mp (mixed (t := fun _ : I => T) (s := fun _ : J => S) (c := c) (d := d)
    (p := p) (q := q) h hs hp hq (test_iff.mpr ht) (test_iff.mpr hu))

#print axioms mixed
#print axioms balanced
end
end SmithMixed.Flag.Bridge.Overlap
