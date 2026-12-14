import SmithUniformBondFace
import SmithOblique

/-! A passive version of the one-sided ordered-support product theorem.
For each charged first word one may take a different linear combination
of the passive labels that makes that word maximal. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)} {g : ∀ l, A l → ℝ}
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}

def MaximalAt (t : Chart E A) (c : E → K) (g : ∀ l, A l → ℝ) (e : E) : Prop :=
  c e ≠ 0 ∧ ∀ f, c f ≠ 0 → (∀ l, g l (t.ix l e) ≤ g l (t.ix l f)) → f = e

omit [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)] in
theorem maximal_slice {a : E → K} {b : F → K} {e : E} (hx : MaximalAt t a g e)
    (ho : ∀ l i j, M l i j ≠ 0 → g l i.1 ≤ g l j.1) (y : ∀ l, B l)
    (hy : act s b (fun l => slice (M l) (t.ix l e)) y ≠ 0) :
    act (t.prod s) (fun u => a u.1 * b u.2) M (fun l => (t.ix l e,y l)) ≠ 0 := by
  classical
  unfold act
  rw [Fintype.sum_prod_type,sum_eq_single e]
  · have hh := mul_ne_zero hx.1 hy
    unfold act at hh
    rw [mul_sum] at hh
    simpa only [Chart.prod,slice,Matrix.of_apply,mul_assoc] using hh
  · intro f _ hne
    refine sum_eq_zero fun j _ => ?_
    by_contra hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
    exact hne (hx.2 f (mul_ne_zero_iff.mp h1).1
      (fun l => ho l _ _ (prod_ne_zero_iff.mp h2 l (mem_univ _))))
  · simp

variable [Fintype I]

def Exposed (t : Chart E A) (c : I → E → K) (g : ∀ l, A l → ℝ) (e : E) : Prop :=
  ∃ w : I → K, MaximalAt t (fun f => ∑ i, w i * c i f) g e

omit [DecidableEq L] [Fintype L] [Fintype E]
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] in
theorem by_label {e : E} {i : I} (h : MaximalAt t (c i) g e) : Exposed t c g e := by
  classical
  refine ⟨fun j => if i = j then 1 else 0,?_⟩
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true] using h

omit [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)] in
theorem exposed_slice {e : E} (hx : Exposed t c g e)
    (ho : ∀ l i j, M l i j ≠ 0 → g l i.1 ≤ g l j.1) (y : ∀ l, B l)
    (hy : union s d (fun l => slice (M l) (t.ix l e)) y ≠ 0) :
    union (t.prod s) (times c d) M (fun l => (t.ix l e,y l)) ≠ 0 := by
  obtain ⟨w,hw⟩ := hx
  obtain ⟨j,hj⟩ := active.mp hy
  have hh := maximal_slice hw ho y hj
  let x := fun l => (t.ix l e,y l)
  have he : ∑ i, w i * act (t.prod s) (times c d (i,j)) M x =
      act (t.prod s) (fun u => (∑ i, w i * c i u.1) * d j u.2) M x := by
    simp only [act,times,mul_sum,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hh)
  exact active.mpr ⟨(i,j),(mul_ne_zero_iff.mp hi).2⟩

theorem exposed_product {u : Law E}
    (hu : ∀ l, u.map (t.ix l) = p l)
    (hi : ∀ l, Function.Injective (g l))
    (hx : ∀ e, 0 < u.w e → Exposed t c g e)
    (hd : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  apply of_order (fun l i => toLex (g l i.1,(q l).w i.2))
  intro N hN
  have ho (l) (i j) (h : N l i j ≠ 0) : g l i.1 ≤ g l j.1 :=
    le_of_not_gt fun h' => ((hN l).2 _ _ h).not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl h'))
  have hr (l) (i j k) (h : N l (i,j) (i,k) ≠ 0) : (q l).w j ≤ (q l).w k :=
    le_of_not_gt fun h' => ((hN l).2 _ _ h).not_gt
      (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h'⟩))
  apply carries_iff.mpr
  intro z b hb
  let w := fun (l : L) (i : A l) => (q l).mean (fun j => z l (i,j))
  have hle (e : E) (he : 0 < u.w e) : b ≤ ∑ l, w l (t.ix l e) := by
    have h := hd (fun l => slice (N l) (t.ix l e))
      (fun l => ⟨ordered_slice (hi l) (hN l).1 (ho l) _,hr l _⟩)
    exact h.test (fun l j => z l (t.ix l e,j)) b
      (fun y hy => hb _ (exposed_slice (hx e he) ho y hy))
  calc
    b = u.mean (fun _ => b) := (u.mean_const b).symm
    _ ≤ u.mean (fun e => ∑ l, w l (t.ix l e)) := u.mean_mono hle
    _ = ∑ l, (u.map (t.ix l)).mean (w l) := by
      simp only [Law.mean_map]
      simp only [Law.mean,mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [hu,w,paired,Law.prod_mean]

#print axioms by_label
#print axioms exposed_product
end
end SmithMixed.Flag.Joint

namespace SmithGauge
open Price SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {K L P Q : Type} [Field K] [Fintype L] [DecidableEq L] {r s : L → ℕ}
    (v : Valuation K ℝ≥0)
    {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    {g : ∀ l, Fin (r l) → ℝ} [Fintype P]

/-- Every charged word may have a different exposing linear combination.
No positivity, common height bound, or uniform product hypothesis is needed. -/
theorem balanced_join_exposed {u : Law (∀ l, Fin (r l))}
    (hm : ∀ l, u.map (fun x => x l) = p l)
    (hi : ∀ l, Function.Injective (g l))
    (hx : ∀ x, 0 < u.w x → Joint.Exposed (siteChart r) (siteFamily v T) g x)
    (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) :=
  site_product v (Joint.exposed_product hm hi hx (site_balanced v hu))

/-- The order on each leg is fixed across all passive labels, but
comparisons between words are required only within a single label. -/
theorem balanced_join_oblique
    (hi : ∀ l, Function.Injective (g l))
    (ho : ∀ j x y, T (j,x) ≠ 0 → T (j,y) ≠ 0 → (∀ l, g l (x l) ≤ g l (y l)) → y = x)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  obtain ⟨u,hm,hw⟩ := site_balanced v ht (fun _ => 1)
    (fun l => (block_identity (p l)).adapted)
  apply balanced_join_exposed v hm hi _ hu
  intro x hx
  obtain ⟨j,hj⟩ := Joint.active.mp (hw x hx)
  have he : T (j,x) ≠ 0 := by
    rw [← act_one T,← site_act v _ (j,x)]
    exact hj
  exact Joint.by_label (i := j) ⟨he,fun y => ho j x y he⟩

#print axioms balanced_join_exposed
#print axioms balanced_join_oblique
end
end SmithGauge
