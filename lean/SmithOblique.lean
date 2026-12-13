import SmithFlagSimple
import SmithOrder

/-! A one-sided sufficient condition for arbitrary changes of grouped
basis. Only the charged entries of the first factor have to be maximal
under one choice of coordinate orders. No top-face assumption is needed. -/

namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem ordered_slice {g : I → ℝ} {M : Matrix (I × J) (I × J) K}
    (hi : Function.Injective g) (hm : M.det ≠ 0)
    (ho : ∀ i j, M i j ≠ 0 → g i.1 ≤ g j.1) (i : I) :
    (slice M i).det ≠ 0 := by
  let D : Matrix (I × J) (I × J) K := Matrix.of fun x y =>
    if x.1 = y.1 then M x y else 0
  have hd : D.det = M.det := by
    rw [det_apply,det_apply]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hn : ∀ j, M (σ j) j ≠ 0
    · have he (j) : (σ j).1 = j.1 :=
        hi (perm_eq (fun x => g x.1) σ (fun x => ho _ _ (hn x)) j)
      simp only [D, Matrix.of_apply,he,ite_true]
    · push Not at hn
      obtain ⟨j,hj⟩ := hn
      have hz : D (σ j) j = 0 := by simp [D,hj]
      rw [prod_eq_zero (f := fun x => D (σ x) x) (mem_univ j) hz,
        prod_eq_zero (f := fun x => M (σ x) x) (mem_univ j) hj]
  apply det_ne_zero_of_left_inverse (B := slice D⁻¹ i)
  ext j k
  have he := congrArg (fun N => N (i,j) (i,k))
    (Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr (hd ▸ hm)))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at he
  rw [sum_eq_single i] at he
  · simpa only [D,slice,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq,
      true_and,ite_true] using he
  · intro l _ hl
    have hz (m) : D (l,m) (i,k) = 0 := by simp [D,hl]
    simp only [hz,mul_zero,sum_const_zero]
  · simp

variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {q : Law E}
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}
    {g : ∀ l, A l → ℝ}

/-- The order need only make the charged entries maximal, and other
entries need not be mutually incomparable. -/
def Maximal (t : Chart E A) (q : Law E) (g : ∀ l, A l → ℝ) : Prop :=
  ∀ e, 0 < q.w e → ∀ f, (∀ l, g l (t.ix l e) ≤ g l (t.ix l f)) → f = e

variable [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]

omit [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    [∀ l, Fintype (A l)] [∀ l, Fintype (B l)] in
theorem ordered_entry (hs : Maximal t q g)
    (ho : ∀ l i j, M l i j ≠ 0 → g l i.1 ≤ g l j.1)
    {e : E} (he : 0 < q.w e) (y : ∀ l, B l) :
    act (t.prod s) (fun u => c u.1 * d u.2) M (fun l => (t.ix l e,y l)) =
      c e * act s d (fun l => slice (M l) (t.ix l e)) y := by
  classical
  unfold act
  rw [Fintype.sum_prod_type, sum_eq_single e]
  · rw [mul_sum]
    apply sum_congr rfl
    intro f _
    simp only [slice,Matrix.of_apply,Chart.prod,mul_assoc]
  · intro e' _ hne
    refine sum_eq_zero fun f _ => ?_
    by_contra hn
    have hm (l) := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2 l (mem_univ _)
    exact hne (hs _ he e' (fun l => ho l _ _ (hm l)))
  · simp

variable [DecidableEq L]

theorem ordered_carries (hs : Maximal t q g)
    (hi : ∀ l, Function.Injective (g l))
    (hm : ∀ l, q.map (t.ix l) = p l)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) (hd : FlagBalance s d r)
    (hM : ∀ l, (M l).det ≠ 0)
    (hr : ∀ l i j k, M l (i,j) (i,k) ≠ 0 → (r l).w j ≤ (r l).w k)
    (ho : ∀ l i j, M l i j ≠ 0 → g l i.1 ≤ g l j.1) :
    Carries (act (t.prod s) (fun u => c u.1 * d u.2) M) (paired p r) := by
  apply carries_iff.mpr
  intro z b hb
  let w := fun (l : L) (i : A l) => (r l).mean (fun j => z l (i,j))
  have hle (e : E) (he : 0 < q.w e) : b ≤ ∑ l, w l (t.ix l e) := by
    have h := hd (fun l => slice (M l) (t.ix l e))
      (fun l => ⟨ordered_slice (hi l) (hM l) (ho l) _,hr l _⟩)
    apply h.test (fun l j => z l (t.ix l e,j)) b
    intro y hy
    refine hb (fun l => (t.ix l e,y l)) ?_
    rw [ordered_entry hs ho he y]
    exact mul_ne_zero (hc _ he) hy
  calc
    b = q.mean (fun _ => b) := (q.mean_const b).symm
    _ ≤ q.mean (fun e => ∑ l, w l (t.ix l e)) := q.mean_mono hle
    _ = ∑ l, (q.map (t.ix l)).mean (w l) := by
      simp only [Law.mean_map]
      simp only [Law.mean,mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [hm,w,paired,Law.prod_mean]

/-- Multiplication by a support law carried by maximal tuples preserves
arbitrary flag balance on the second factor. Zero weights are allowed. -/
theorem maximal_product
    (hm : ∀ l, q.map (t.ix l) = p l)
    (hi : ∀ l, Function.Injective (g l)) (hx : Maximal t q g)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) (hd : FlagBalance s d r) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) := by
  apply arbitrary_order (a := fun l i => toLex (g l i.1,(r l).w i.2))
  intro N hN
  refine ordered_carries hx hi hm hc hd (fun l => (hN l).1) ?_ ?_
  · intro l i j k h
    exact le_of_not_gt fun h' => ((hN l).2 _ _ h).not_gt
      (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h'⟩))
  · intro l i j h
    exact le_of_not_gt fun h' => ((hN l).2 _ _ h).not_gt
      (Prod.Lex.toLex_lt_toLex.mpr (.inl h'))

/- Tight supports with injective labels and constant total label have
incomparable distinct tuples. An upper bound attained at charged tuples
is enough. -/
omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, Fintype (A l)] in
theorem maximal_of_tight (hi : ∀ l, Function.Injective (g l))
    (ht : Function.Injective (tuple t))
    (he : ∀ e, 0 < q.w e → ∀ f, (∑ l, g l (t.ix l f)) ≤ ∑ l, g l (t.ix l e)) :
    Maximal t q g := by
  intro e hq f hf
  apply ht
  funext l
  apply hi l
  exact ((hf l).eq_of_not_lt (fun h => (he e hq f).not_gt
    (sum_lt_sum (fun j _ => hf j) ⟨l,mem_univ _,h⟩))).symm

#print axioms ordered_carries
#print axioms maximal_product
#print axioms maximal_of_tight
end
end SmithMixed.Flag
