import SmithBridgeTail

/-! Testing two active legs with independent offsets on the others. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

theorem cover_rest (l r i : L) : i = l ∨ i = r ∨ i ∈ rest l r := by
  simp [rest]; tauto

theorem stable_rest (h : l ≠ r) (ht : Test t c p)
    (hs : ∀ i ∈ rest l r, Subsingleton (A i)) :
    Stable (fun i => flat l r (t i) (c i)) (p l) (p r) := by
  intro M N hm hn u v b hb
  obtain ⟨W,hl,hr,hw⟩ := replaceTwo (V := fun i => Matrix (A i) (A i) K) h (fun _ => 1) M N
  obtain ⟨z,hz,hz',hh⟩ := replaceTwo (V := fun i => A i → ℝ) h (fun _ _ => 0) u v
  have ha (i : L) : Adapted (p i) (W i) := by
    rcases cover_rest l r i with hi | hi | hi
    · subst i; rwa [hl]
    · subst i; rwa [hr]
    rw [hw i hi]
    exact ⟨by simp,fun x y _ => ((hs i hi).elim x y) ▸ le_rfl⟩
  have ht' : b ≤ ∑ i, (p i).mean (z i) := by
    apply ht _ ha
    intro j x hx
    rw [sum_rest h,hz,hz',sum_eq_zero (fun i hi => by rw [hh i hi]),add_zero]
    rw [← entry_left h _ _ _ _ (fun e i hi => by
      rw [hw i hi,(hs i hi).elim (x i) ((t j).ix i e), Matrix.one_apply_eq]),hl,hr] at hx
    exact hb j _ _ hx
  rwa [sum_rest h,hz,hz',sum_eq_zero (fun i hi => by rw [hh i hi, Law.mean_const]),add_zero] at ht'

theorem offset_rest (h : l ≠ r) (ht : Test s d q)
    (D : ∀ i, Matrix (B i) (B i) K) (hd : ∀ i ∈ rest l r, Adapted (q i) (D i))
    (z : ∀ i, B i → ℝ) (a : ℝ) :
    Offset (fun j : J × (∀ i, B i) =>
      flat r l (s j.1) (residue l r (s j.1) (d j.1) D j.2)) (q r) (q l)
      (fun j => a - ∑ i ∈ rest l r, z i (j.2 i))
      (a - ∑ i ∈ rest l r, (q i).mean (z i)) := by
  intro M N hm hn u v hb
  obtain ⟨W,hl,hr,hw⟩ := replaceTwo h D N M
  obtain ⟨w,wl,wr,ww⟩ := replaceTwo h z v u
  have ha (i : L) : Adapted (q i) (W i) := by
    rcases cover_rest l r i with hi | hi | hi
    · subst i; rwa [hl]
    · subst i; rwa [hr]
    rw [hw i hi]; exact hd i hi
  have ht' : a ≤ ∑ i, (q i).mean (w i) := by
    apply ht _ ha
    intro j x hx
    rw [← entry_right h _ _ _ _ _ hw,hl,hr] at hx
    rw [sum_rest h,wl,wr,add_comm (v _)]
    rw [sum_congr (s₂ := rest l r) (g := fun i => z i (x i)) rfl (fun i hi => by rw [ww i hi])]
    exact sub_le_iff_le_add.mp (hb (j,x) _ _ hx)
  rw [sum_rest h,wl,wr,add_comm ( (q l).mean v),
    sum_congr (s₂ := rest l r) (g := fun i => (q i).mean (z i))
      rfl (fun i hi => by rw [ww i hi])] at ht'
  exact sub_le_iff_le_add.mpr ht'

#print axioms offset_rest
#print axioms stable_rest
end
end SmithMixed.Flag.Bridge
