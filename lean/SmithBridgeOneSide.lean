import SmithBridgeSlice

/-! Any matrix family with singleton spectators preserves filtered
balance of arbitrary tensors, for positive laws on the crossed axes. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

theorem point_adapted {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p : Law X} {q : Law Y} {M : Matrix (X × Y) (X × Y) K} (x : X) (h : Subsingleton X)
    (hm : Adapted (p.prod q) M) :
    Adapted q (M.submatrix (fun y => (x,y)) (fun y => (x,y))) := by
  let e : Y ≃ X × Y :=
    ⟨fun y => (x,y),Prod.snd,fun _ => rfl,fun a => Prod.ext (h.elim _ _) rfl⟩
  have hp : p.w x = 1 := by
    let : Unique X := ⟨⟨x⟩,fun j => h.elim j _⟩
    exact (Fintype.sum_unique p.w).symm.trans p.total
  refine ⟨(Matrix.det_submatrix_equiv_self e M).trans_ne hm.1,fun i j he => ?_⟩
  simpa only [Law.prod,hp,one_mul] using hm.2 (x,i) (x,j) he

theorem point_mean {X Y : Type} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (x : X) (h : Subsingleton X) (z : X × Y → ℝ) :
    (p.prod q).mean z = q.mean (fun y => z (x,y)) := by
  rw [Law.prod_mean]
  exact (congrArg p.mean (show (fun a => q.mean (fun y => z (a,y))) =
      (fun _ => q.mean (fun y => z (x,y))) from
    funext fun a => by rw [h.elim a x])).trans (p.mean_const _)

theorem one_side [Fintype I] (h : l ≠ r) (hs : ∀ i ∈ rest l r, Subsingleton (A i))
    (hp : ∀ i, 0 < (p r).w i) (hq : ∀ i, 0 < (q l).w i)
    (ht : Test t c p) (hu : Test s d q) :
    Test (fun u : I × J => (t u.1).prod (s u.2)) (Joint.times c d) (paired p q) := by
  intro M hM z b hb
  have hn (i : L) : Nonempty (A i) := by
    obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero ((p i).total.trans_ne one_ne_zero)
    exact ⟨x⟩
  let a := fun i => Classical.choice (hn i)
  let D := fun i => (M i).submatrix (fun y => (a i,y)) (fun y => (a i,y))
  let v := fun i y => z i (a i,y)
  have hd : ∀ i ∈ rest l r, Adapted (q i) (D i) :=
    fun i hi => point_adapted (a i) (hs i hi) (hM i)
  rw [sum_rest h]
  unfold paired
  rw [← prod_swap (q l) (p l),sum_congr rfl
    (fun i hi => point_mean (p i) (q i) (a i) (hs i hi) (z i))]
  apply sub_le_iff_le_add.mp
  refine offset_product hp hq (stable_rest h ht hs) (offset_rest h hu D hd v b)
    (swap_adapted (hM l)) (hM r) _ _ ?_
  intro i j w y he
  obtain ⟨x,hl,hr,hx⟩ := replaceTwo (V := fun i => A i × B i) h
    (fun k => (a k,j.2 k)) w.swap y
  have hh := cross_rest h (t i) (s j.1) (c i) (d j.1) M x D j.2 (by
    intro e f k hk
    simp only [hx k hk,Chart.prod,D,submatrix_apply,(hs k hk).elim ((t i).ix k e) (a k)])
  rw [hl,hr,Prod.swap_swap] at hh
  have hh' := hb (i,j.1) x (hh.symm.trans_ne he)
  rw [sum_rest h,hl,hr,sum_congr (s₂ := rest l r) (g := fun i => v i (j.2 i))
    rfl (fun i hi => by rw [hx i hi])] at hh'
  exact sub_le_iff_le_add.mpr hh'

set_option maxHeartbeats 600000 in
theorem one_side_balanced [Fintype I] {T : Chart E A} {S : Chart F B}
    (h : l ≠ r) (hs : ∀ i ∈ rest l r, Subsingleton (A i))
    (hp : ∀ i, 0 < (p r).w i) (hq : ∀ i, 0 < (q l).w i)
    (ht : Joint.Balanced T c p) (hu : Joint.Balanced S d q) :
    Joint.Balanced (T.prod S) (Joint.times c d) (paired p q) :=
  test_iff.mp (one_side (t := fun _ : I => T) (s := fun _ : J => S) (c := c) (d := d)
    (p := p) (q := q) h hs hp hq (test_iff.mpr ht) (test_iff.mpr hu))

#print axioms one_side
#print axioms one_side_balanced
end
end SmithMixed.Flag.Bridge
