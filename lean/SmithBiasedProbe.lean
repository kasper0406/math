import SmithBiasedSlice

/-! A common outer elimination order works for different conditional laws.
The two still active legs are compared by the matrix-family theorem. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}
    {l r : L} {k : ∀ i, A i → ℕ} {a : ∀ i,A i}
    {M : ∀ i, Matrix (A i × B i) (A i × B i) K}

def Compatible {A : Type} [Fintype A] (k : A → ℕ) (p : Law A) :=
  ∀ i j, p.w i < p.w j → k i < k j

def flipKey {U V : Type} (f : V → ℕ) (k : U → ℕ) (i : U × V) :=
  toLex (f i.2,(k i.1 : ℝ))

theorem flipKey_le {U V : Type} [Fintype U] [Fintype V] {f : V → ℕ} {k : U → ℕ} {p : Law U}
    (h : Compatible k p) {i j : V × U} (he : flipKey f k i.swap ≤ flipKey f k j.swap) :
    Bridge.key f p i ≤ Bridge.key f p j := by
  apply le_of_not_gt
  intro hn
  rcases Prod.Lex.toLex_lt_toLex.mp hn with ha | ⟨hb,hc⟩
  · exact he.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl ha))
  exact he.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hb,Nat.cast_lt.mpr (h _ _ hc)⟩))

variable [Fintype I]

def sectionMatrix (l r : L) (t : Chart E A) (c : I → E → K) (a : ∀ i,A i)
    (w : I → K) := flat l r t (cut l r t (mix c w) a)

def Realizes (l r : L) (t : Chart E A) (c : I → E → K) (k : ∀ i,A i → ℕ)
    (a : ∀ i,A i) (P : Law (A l)) (R : Law (A r)) :=
  ∃ (Z : Type) (_ : Fintype Z) (w : Z → I → K), (∀ j, Leading l r t (mix c (w j)) k a) ∧
    Stable (fun j => sectionMatrix l r t c a (w j)) P R

set_option maxHeartbeats 600000 in
theorem test_section (h : l ≠ r) {P : Law (A l)} {R : Law (A r)}
    (hw : Realizes l r t c k a P R) (hk : ∀ i, Function.Injective (k i))
    (hP : Compatible (k l) P) (hR : Compatible (k r) R)
    (hp : ∀ i, 0 < R.w i) (hq : ∀ i, 0 < (q l).w i)
    (hs : Balanced s d q)
    {f : B l → ℕ} (hi : Function.Injective f) (ho : Compatible f (q l))
    (hd : ∀ i, (M i).det ≠ 0)
    (hl : ∀ i j, M l i j ≠ 0 → flipKey f (k l) i ≤ flipKey f (k l) j)
    (hr : ∀ i, i ≠ l → ∀ u v, M i u v ≠ 0 → Bridge.key (k i) (q i) u ≤ Bridge.key (k i) (q i) v)
    {z : ∀ i,A i × B i → ℝ} {b : ℝ}
    (hb : ∀ x, Joint.union (t.prod s) (times c d) M x ≠ 0 → b ≤ ∑ i,z i (x i)) :
    b ≤ (P.prod (q l)).mean (z l) + (R.prod (q r)).mean (z r) +
      ∑ i ∈ rest l r, (q i).mean (fun y => z i (a i,y)) := by
  obtain ⟨Z,hZ,w,hw,hX⟩ := hw
  let v := fun i y => z i (a i,y)
  have he (i : L) (hi : i ∈ rest l r) : i ≠ l := (mem_erase.mp (mem_erase.mp hi).2).1
  have ha (i : L) (hi : i ∈ rest l r) : Adapted (q i) (blocks M a i) :=
    diagonal_adapted (hk i) (hd i) (hr i (he i hi)) (a i)
  have hm : ((M l).submatrix Prod.swap Prod.swap).det ≠ 0 :=
    (Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _) _).trans_ne (hd l)
  rw [← prod_swap (q l) P]
  apply sub_le_iff_le_add.mp
  refine ordered_offset hp hq hX (offset_rest h (test_iff.mpr hs) (blocks M a) ha v b)
    hi (hk r) ho hR hm (fun i j he => flipKey_le hP (hl _ _ he)) (hd r) (hr r h.symm) _ _ ?_
  intro i j u y hu
  obtain ⟨x,hxl,hxr,hx⟩ := replaceTwo (V := fun i => A i × B i) h
    (fun k => (a k,j.2 k)) u.swap y
  have hh := cross_leading (s := s) (M := M) h (d j.1) (hw i)
    (fun m hi u v hn => outer (hr m (he m hi) u v hn)) x j.2 hx
  rw [hxl,hxr,Prod.swap_swap] at hh
  have hh' := hb x (active_mix (j := j.1) (hh.symm.trans_ne hu))
  rw [sum_rest h,hxl,hxr,sum_congr (s₂ := rest l r) (g := fun i => v i (j.2 i))
    rfl (fun i hi => by rw [hx i hi])] at hh'
  exact sub_le_iff_le_add.mpr hh'

#print axioms test_section
end
end SmithMixed.Flag.Joint.Biased
