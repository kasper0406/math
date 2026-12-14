import SmithUniformPassive

/-! The two-face reduction with vector coefficients. Only words with
a nonzero passive coefficient are subject to the height upper bounds. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)} {a : L → ℝ}

theorem graded (hp : ∀ l i, 0 < (p l).w i) (ha : ∀ l, 0 < a l)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (h : Balanced t c p) : Graded t (fun j => face t p a (c j)) p := by
  intro N hN
  have he : blocks p N = N := by
    funext l
    ext i j
    by_cases hz : N l i j = 0
    · simp [blocks,grade,hz]
    simp [blocks,grade,(hN l).2 i j hz]
  have had := fun l => (hN l).adapted
  obtain ⟨u,hu,hc⟩ := h N had
  refine ⟨u,hu,fun x hx => ?_⟩
  have hh (y) (hy : 0 < u.w y) : height p a y ≤ target p a := by
    obtain ⟨j,hj⟩ := active.mp (hc y hy)
    exact act_bound hp ha ht had hj
  have hx' := mean_tight (f := height p a) (mean_height (f := id) hu a) hh x hx
  obtain ⟨j,hj⟩ := active.mp (hc x hx)
  refine active.mpr ⟨j,?_⟩
  have hf := act_face hp ha ht had (c j) x
  rw [he,ite_eq_left hx'] at hf
  exact hf.trans_ne hj

theorem product [Fintype I] [Fintype J] (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l j, 0 < (q l).w j) (ha : ∀ l, 0 < a l)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (hs : ∀ e, height q a (tuple s e) ≤ target q a)
    (hc : Balanced t c p) (hd : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  have hb := pairs hprod hp hq (graded hp ha ht hc) (graded hq ha hs hd)
  apply of_order (fun l => key (p l) (q l))
  intro N hN
  obtain ⟨u,hu,hw⟩ := hb (trimmed p q N)
    (fun l => trim_block (hp l) (hN l).1 (hN l).2)
  refine ⟨u,hu,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := active.mp (hw x hx)
  exact active.mpr ⟨j,top_survives hp hq ha ht hs (fun l => (hN l).2)
    (c := c j.1) (d := d j.2) hj⟩

def narrow (t : Chart E A) (S : E → Prop) : Chart (Subtype S) A where
  ix l e := t.ix l e.val
  c e := t.c e.val

def restrict (c : I → E → K) (S : E → Prop) (j : I) (e : Subtype S) := c j e.val

theorem narrower {S : E → Prop} [DecidablePred S] (hs : ∀ i e, c i e ≠ 0 → S e)
    (hc : Balanced t c p) : Balanced (narrow t S) (restrict c S) p := by
  intro M hM
  obtain ⟨u,hu,hw⟩ := hc M hM
  refine ⟨u,hu,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := active.mp (hw x hx)
  refine active.mpr ⟨j,?_⟩
  suffices he : act (narrow t S) (restrict c S j) M x = act t (c j) M x by exact he.trans_ne hj
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro e he
    have hz : c j e = 0 := by
      by_contra hn
      exact he ⟨⟨e,hs j e hn⟩,rfl⟩
    rw [hz,zero_mul]
  · intro e; rfl

theorem widen {S : E → Prop} {R : F → Prop} [DecidablePred S] [DecidablePred R]
    (hs : ∀ i e, c i e ≠ 0 → S e) (hr : ∀ j f, d j f ≠ 0 → R f)
    (h : Balanced ((narrow t S).prod (narrow s R)) (times (restrict c S) (restrict d R))
      (paired p q)) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  intro M hM
  obtain ⟨u,hu,hw⟩ := h M hM
  refine ⟨u,hu,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := active.mp (hw x hx)
  refine active.mpr ⟨j,?_⟩
  suffices he : act ((narrow t S).prod (narrow s R)) (times (restrict c S) (restrict d R) j) M x =
      act (t.prod s) (times c d j) M x by exact he.symm.trans_ne hj
  let f := fun e : Subtype S × Subtype R => (e.1.val,e.2.val)
  have hi : Function.Injective f := by
    intro e e' h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  apply Fintype.sum_of_injective f hi
  · intro e he
    by_contra hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1
    exact he ⟨(⟨e.1,hs _ _ h1⟩,⟨e.2,hr _ _ h2⟩),rfl⟩
  · intro e; rfl

theorem support_product [Fintype I] [Fintype J] (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l j, 0 < (q l).w j) (ha : ∀ l, 0 < a l)
    (ht : ∀ i e, c i e ≠ 0 → height p a (tuple t e) ≤ target p a)
    (hs : ∀ j e, d j e ≠ 0 → height q a (tuple s e) ≤ target q a)
    (hc : Balanced t c p) (hd : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  exact widen ht hs (product hprod hp hq ha (fun e => e.property) (fun e => e.property)
    (narrower ht hc) (narrower hs hd))

#print axioms graded
#print axioms product
#print axioms support_product
end
end SmithMixed.Flag.Joint
