import SmithBiasedProject

/-! Any family supported over an ordered antichain off one leg, with
a separate label leg distinguishing the projected tuples. No triangular
basis restriction on the grouped product remains in the conclusion. -/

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

variable {g : ∀ i,A r → A i}
    {f : B l → ℕ} {u : A l × B l → ℝ}

theorem reads (h : l ≠ r) (hg : Follows l r t c g) (ht : Checks l t c p)
    (i : L) (hi : i ≠ l) (u : A i → ℝ) :
    (p r).mean (fun d => u (g i d)) ≤ (p i).mean u := by
  obtain ⟨v,hv,he⟩ := draw h hg ht (block_identity _).adapted
  rw [← hv r,← hv i,Law.mean_map,Law.mean_map]
  exact v.mean_mono (fun x hx => (congrArg u ((he x hx).1 i hi)).symm.le)

set_option maxHeartbeats 600000 in
theorem axis_test (h : l ≠ r) (hg : Follows l r t c g) (hk : Separate l r g k)
    (hj : ∀ i, Function.Injective (k i)) (hp : ∀ i,0 < (p r).w i)
    (ht : Checks l t c p) (hs : Balanced s d q)
    (hi : Function.Injective f) (ho : Compatible f (q l))
    (hd : ∀ i, (M i).det ≠ 0)
    (hl : ∀ i j, M l i j ≠ 0 → Bridge.key f (p l) i.swap ≤ Bridge.key f (p l) j.swap)
    (hr : ∀ i, i ≠ l → ∀ u v, M i u v ≠ 0 →
      Bridge.key (k i) (q i) u ≤ Bridge.key (k i) (q i) v) :
    Carries (Joint.union (t.prod s) (times c d) M) (paired p q) := by
  apply carries_iff.mpr
  intro z b hb
  let V := (M l).submatrix Prod.swap Prod.swap
  have hd' : V.det ≠ 0 :=
    (Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _) _).trans_ne (hd l)
  have he (x : B l) : Adapted (p l) (slice V x) :=
    diagonal_adapted hi hd' (fun i j h => hl i.swap j.swap h) x
  choose a j ha hmean using fun x => best_row h hg ht hp (he x) (fun u => z l (u,x))
  let G (w : A r) := reply l r t c g w M (fun x => a x w) (fun x => j x w)
  let Y (w : A r) := Function.update (fun i y => (g i w,y)) l
      (fun x : B l => (a x w,x))
  have hl' (x y) (hn : M l x y ≠ 0) : f x.2 ≤ f y.2 := outer (hl _ _ hn)
  have hr' (i) (hi : i ≠ l) (x y) (hn : M i x y ≠ 0) : k i x.1 ≤ k i y.1 :=
    outer (hr i hi _ _ hn)
  have hh (w : A r) (i : L) : Adapted (q i) (G w i) := by
    by_cases hne : i = l
    · subst i
      unfold G reply
      rw [Function.update_self]
      exact response_adapted hi ho hl' (fun y => ha y w)
    unfold G reply
    rw [Function.update_of_ne hne]
    exact diagonal_adapted (hj i) (hd i) (hr i hne) _
  let score := fun (i : L) w => (q i).mean (fun y => z i (Y w i y))
  have hw (w) : b ≤ ∑ i,score i w := by
    apply (hs (G w) (hh w)).test (fun i y => z i (Y w i y))
    intro y hy
    obtain ⟨m,hm⟩ := active.mp hy
    refine hb (fun i => Y w i (y i)) (active.mpr ⟨(j (y l) w,m),?_⟩)
    exact (reply_act (s := s) hg hk hr' w (fun x => a x w) (fun x => j x w) (d m) y
      (fun i => Y w i (y i)) (by simp [Y]) (fun i h => by simp [Y,h])).symm.trans_ne hm
  have hb' : (p r).mean (fun _ => b) ≤ (p r).mean (fun w => ∑ i,score i w) :=
    (p r).mean_mono (fun w _ => hw w)
  rw [Law.mean_const] at hb'
  refine hb'.trans ?_
  rw [show (p r).mean (fun w => ∑ i,score i w) = ∑ i,(p r).mean (score i) by
    simp only [Law.mean,mul_sum]
    rw [sum_comm]]
  apply sum_le_sum
  intro i _
  by_cases hn : i = l
  · subst i
    have hm := (q l).mean_mono (fun x _ => hmean x)
    unfold score Y paired
    simp only [Function.update_self,Law.prod_mean]
    simp only [Law.mean,mul_sum] at hm ⊢
    rw [sum_comm]
    refine le_trans ?_ (hm.trans_eq ?_)
    · exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simpa only [score,Y,Function.update_of_ne hn,paired,Law.prod_mean] using
    reads h hg ht i hn (fun a => (q i).mean (fun y => z i (a,y)))

theorem checked_product (h : l ≠ r) (hg : Follows l r t c g) (hk : Separate l r g k)
    (hj : ∀ i, Function.Injective (k i)) (hp : ∀ i,0 < (p r).w i)
    (ht : Checks l t c p) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  obtain ⟨f,hi,ho⟩ := refine_order (q l).w
  let v := fun i => Bridge.key (k i) (q i)
  let W := Function.update v l (fun x => Bridge.key f (p l) x.swap)
  apply of_order W
  intro N hN
  refine axis_test h hg hk hj hp ht hs hi ho (fun i => (hN i).1) ?_ ?_
  · intro i j he
    simpa only [W,Function.update_self] using (hN l).2 i j he
  intro i hn u w he
  simpa only [W,Function.update_of_ne hn] using (hN i).2 u w he

theorem projected_product (h : l ≠ r) (hg : Follows l r t c g) (hk : Separate l r g k)
    (hj : ∀ i, Function.Injective (k i)) (hp : ∀ i,0 < (p r).w i)
    (ht : Balanced t c p) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) :=
  checked_product h hg hk hj hp (checks_of l ht) hs

#print axioms projected_product
end
end SmithMixed.Flag.Joint.Biased
