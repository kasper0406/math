import SmithFlagProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Product balance with a simple probability spectrum on one factor.
The second factor may have arbitrary ties, including uniform marginals. -/
namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def slice (M : Matrix (I × J) (I × J) K) (i : I) : Matrix J J K :=
  Matrix.of fun j k => M (i,j) (i,k)

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem slice_entry {M : Matrix (I × J) (I × J) K} (i k : I) (j l : J)
    (h : ∀ a b, M a b ≠ 0 → a.1 = b.1) :
    M (i,j) (k,l) = (1 : Matrix I I K) i k * slice M i j l := by
  by_cases he : i = k
  · subst k
    simp [slice]
  rw [Matrix.one_apply_ne he,zero_mul]
  by_contra hn
  exact he (h _ _ hn)

theorem slice_block {p : Law I} {r : Law J} {M : Matrix (I × J) (I × J) K}
    (hin : Function.Injective p.w) (hm : PairBlock p r M) (i : I) :
    Block r (slice M i) := by
  refine ⟨?_,fun j k h => (hm.2 (i,j) (i,k) h).2⟩
  apply det_ne_zero_of_left_inverse (B := slice M⁻¹ i)
  ext j k
  have he := congrArg (fun N => N (i,j) (i,k))
    (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm.1))
  simp only [Matrix.mul_apply,Fintype.sum_prod_type] at he
  rw [sum_eq_single i] at he
  · simpa only [slice,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq,
      true_and] using he
  · intro l _ hl
    apply sum_eq_zero
    intro m _
    have hz : M (l,m) (i,k) = 0 := by
      by_contra hn
      exact hl (hin (hm.2 _ _ hn).1)
    rw [hz,mul_zero]
  · simp

variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)}
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}

theorem split_entry (hin : ∀ l, Function.Injective (p l).w)
    (hM : ∀ l, PairBlock (p l) (r l) (M l)) (x : ∀ l, A l) (y : ∀ l, B l) :
    act (t.prod s) (fun u => c u.1 * d u.2) M (fun l => (x l,y l)) =
      act t c (fun _ => 1) x * act s d (fun l => slice (M l) (x l)) y := by
  unfold act
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have h (l : L) : M l (x l,y l) ((t.prod s).ix l (e,f)) =
      (1 : Matrix (A l) (A l) K) (x l) (t.ix l e) * slice (M l) (x l) (y l) (s.ix l f) :=
    slice_entry _ _ _ _ (fun i j he => hin l ((hM l).2 i j he).1)
  simp only [h,prod_mul_distrib]
  ring

variable [DecidableEq L]

/-- At each first output word, use the law of the second factor in the
bases indexed by that word. Taking weighted means twice suffices. -/
theorem simple_pair (hin : ∀ l, Function.Injective (p l).w)
    (hc : Carries (act t c (fun _ => 1)) p) (hd : BlockBalance s d r) :
    PairBalance t s c d p r := by
  intro N hN
  apply carries_iff.mpr
  intro z b hb
  let w := fun (l : L) (i : A l) => (r l).mean (fun j => z l (i,j))
  have hs (x : ∀ l, A l) (hx : act t c (fun _ => 1) x ≠ 0) : b ≤ ∑ l, w l (x l) := by
    have h := hd (fun l => slice (N l) (x l)) (fun l => slice_block (hin l) (hN l) _)
    apply h.test (fun l j => z l (x l,j)) b
    intro y hy
    refine hb (fun l => (x l,y l)) ?_
    rw [split_entry hin hN]
    exact mul_ne_zero hx hy
  simpa only [w,Law.prod_mean] using hc.test w b hs

theorem block_identity (p : Law I) : Block p (1 : Matrix I I K) := by
  refine ⟨by simp,fun i j h => ?_⟩
  have he : i = j := by by_contra hn; exact h (Matrix.one_apply_ne hn)
  rw [he]

/-- Every graded product tie is allowed even if only one factor has
simple spectra and the other has arbitrary multiplicities. -/
theorem simple_product {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (hs : ∀ e, height r a (tuple s e) ≤ target r a)
    (hin : ∀ l, Function.Injective (p l).w)
    (hc : Carries (act t c (fun _ => 1)) p) (hd : FlagBalance s d r) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) := by
  apply of_pair_balance hp hr ha ht hs
  have he : blocks p (fun _ => (1 : Matrix _ _ K)) = (fun _ => 1) := by
    funext l
    ext i j
    by_cases h : i = j <;> simp [blocks,grade,Matrix.one_apply,h]
  apply simple_pair hin _ ((flag_iff_block hr ha hs d).mp hd)
  have hh := (carries_face_iff hp ha ht
    (fun l => (block_identity (K := K) (p l)).adapted) c).mp hc
  rwa [he] at hh

/-- Sufficient separation inside the charged profile, checked on each
factor individually. Coordinates outside the profile are unconstrained. -/
def UniqueProfile (t : Chart E A) (p : ∀ l, Law (A l)) (q : Law E) : Prop :=
  ∀ e, 0 < q.w e → ∀ f, (∀ l, (p l).w (t.ix l e) = (p l).w (t.ix l f)) → f = e

omit [DecidableEq L] in
theorem profile_survives {q : Law E} {u : Law F}
    (ht : UniqueProfile t p q) (hs : UniqueProfile s r u)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) (hd : ∀ f, 0 < u.w f → d f ≠ 0)
    (hM : ∀ l, PairBlock (p l) (r l) (M l))
    (σ : ∀ l, Equiv.Perm (A l × B l)) (hn : ∀ l j, M l (σ l j) j ≠ 0)
    (x : E × F) (hx : 0 < (q.prod u).w x) :
    act (t.prod s) (fun v => c v.1 * d v.2) M (fun l => σ l ((t.prod s).ix l x)) ≠ 0 := by
  classical
  have he : 0 < q.w x.1 := pos_of_mul_pos_left hx (u.nn x.2)
  have hf : 0 < u.w x.2 := pos_of_mul_pos_right hx (q.nn x.1)
  unfold act
  rw [sum_eq_single x]
  · exact mul_ne_zero (mul_ne_zero (hc x.1 he) (hd x.2 hf))
      (prod_ne_zero_iff.mpr fun l _ => hn l _)
  · intro y _ hne
    by_contra h
    have hh (l : L) := (hM l).2 _ _ (prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2 l
      (mem_univ _))
    have hg (l : L) := (hM l).2 _ _ (hn l ((t.prod s).ix l x))
    exact hne (Prod.ext (ht _ he _ (fun l => (hg l).1.symm.trans (hh l).1))
      (hs _ hf _ (fun l => (hg l).2.symm.trans (hh l).2)))
  · simp

theorem profile_pair {q : Law E} {u : Law F}
    (hm : ∀ l, q.map (t.ix l) = p l) (hn : ∀ l, u.map (s.ix l) = r l)
    (ht : UniqueProfile t p q) (hs : UniqueProfile s r u)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) (hd : ∀ f, 0 < u.w f → d f ≠ 0) :
    PairBalance t s c d p r := by
  intro N hN
  have ha (l : L) : Adapted ((p l).prod (r l)) (N l) := by
    refine ⟨(hN l).1,fun i j h => ?_⟩
    obtain ⟨he,hf⟩ := (hN l).2 i j h
    simp only [Law.prod,he,hf,le_refl]
  choose σ hp hσ using fun l => pivots (ha l)
  let f := fun x : E × F => fun l => σ l ((t.prod s).ix l x)
  refine ⟨(q.prod u).map f,fun l => ?_,fun x hx => ?_⟩
  · rw [Law.map_map]
    change (q.prod u).map (fun x => σ l ((t.prod s).ix l x)) = _
    rw [← Law.map_map]
    simp only [Chart.prod,Law.map_prod,hm,hn]
    exact law_perm _ _ (hσ l)
  · classical
    have hex : ∃ v, f v = x ∧ 0 < (q.prod u).w v := by
      by_contra! h
      apply hx.not_ge
      unfold Law.map
      refine sum_nonpos fun v _ => ?_
      split
      · exact h _ (by assumption)
      exact le_rfl
    obtain ⟨v,rfl,hv⟩ := hex
    exact profile_survives ht hs hc hd hN σ hp v hv

omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem charged_face {q : Law E} {a : L → ℝ}
    (hm : ∀ l, q.map (t.ix l) = p l) (ht : Top t p q a)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) :
    ∀ e, 0 < q.w e → face t p a c e ≠ 0 := by
  intro e he
  have hh : height p a (tuple t e) = target p a :=
    mean_tight (f := fun i => height p a (tuple t i)) (mean_height (f := tuple t) hm a)
      (fun i _ => ht.bound hm i) e he
  simpa only [face,hh,ite_true] using hc e he

/-- Only the individual charged profiles need to be unique. Grouped
profiles can collide on every leg simultaneously. -/
theorem profile_product {q : Law E} {u : Law F} {a : L → ℝ}
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j) (ha : ∀ l, 0 < a l)
    (hm : ∀ l, q.map (t.ix l) = p l) (hn : ∀ l, u.map (s.ix l) = r l)
    (ht : Top t p q a) (hs : Top s r u a)
    (hx : UniqueProfile t p q) (hy : UniqueProfile s r u)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) (hd : ∀ f, 0 < u.w f → d f ≠ 0) :
    FlagBalance (t.prod s) (fun v => c v.1 * d v.2) (paired p r) :=
  (pair_iff hp hr ha hm hn ht hs).mpr
    (profile_pair hm hn hx hy (charged_face hm ht hc) (charged_face hn hs hd))

#print axioms slice_block
#print axioms simple_pair
#print axioms simple_product
#print axioms profile_pair
#print axioms profile_product
end
end SmithMixed.Flag
