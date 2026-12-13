import SmithFlagRepeat

/-! Lifting pair blocks on the original words to the two expanded spaces. -/
namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

variable {K I J Y Z S R : Type} [Field K] [Fintype I] [Fintype J] [Fintype Y]
    [Fintype Z] [Fintype S] [Fintype R]
    {p : Law I} {r : Law J} {q : Law Y} {u : Law Z}
    (C : Copies p q S) (D : Copies r u R)

namespace Copies

def liftPair (M : Matrix (I × J) (I × J) K) : Matrix (Y × Z) (Y × Z) K :=
  Matrix.of fun x y =>
    if C.tag x.1 = C.tag y.1 ∧ D.tag x.2 = D.tag y.2 then
      M (C.base x.1,D.base x.2) (C.base y.1,D.base y.2)
    else 0

def select (s : S) (t : R) (i : I × J) := (C.pick s i.1,D.pick t i.2)

variable [DecidableEq I] [DecidableEq J] {M : Matrix (I × J) (I × J) K}
    (hM : PairBlock p r M)
include hM

theorem lift_entry (s : S) (t : R) (i j : I × J) :
    liftPair C D M (select C D s t i) (select C D s t j) = M i j := by
  simp only [liftPair,select,Matrix.of_apply,C.proj,D.proj,C.equiv,D.equiv,Prod.mk.eta]
  split
  · rfl
  · next hn =>
    exact Eq.symm (by_contra fun h => hn (hM.2 i j h))

theorem lift_action (s : S) (t : R) (v : Y × Z → K) :
    M *ᵥ (v ∘ select C D s t) = (liftPair C D M *ᵥ v) ∘ select C D s t := by
  funext i
  have hi : Function.Injective (select C D s t) :=
    fun a b h => Prod.ext (C.inj s (congrArg Prod.fst h)) (D.inj t (congrArg Prod.snd h))
  apply Fintype.sum_of_injective (select C D s t) hi
  · intro j hj
    have hn : ¬(C.tag (C.pick s i.1) = C.tag j.1 ∧ D.tag (D.pick t i.2) = D.tag j.2) :=
      fun h => hj ⟨(C.base j.1,D.base j.2),
        Prod.ext (C.whole s _ _ h.1.symm) (D.whole t _ _ h.2.symm)⟩
    simp [liftPair,select,hn]
  · intro j
    simp only [Function.comp_apply,lift_entry C D hM]

theorem lift_det [DecidableEq Y] [DecidableEq Z] : (liftPair C D M).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hv
  funext x
  obtain ⟨s,hs⟩ := C.cover x.1
  obtain ⟨t,ht⟩ := D.cover x.2
  have hh : M *ᵥ (v ∘ select C D s t) = 0 := by rw [lift_action C D hM,he]; rfl
  have h := congrFun (eq_zero_of_mulVec_eq_zero hM.1 hh) (C.base x.1,D.base x.2)
  simpa only [Function.comp_apply,select,hs,ht,Prod.mk.eta,Pi.zero_apply] using h

def allowed (s : S) (a x : Y) : Prop :=
  C.tag a = C.tag x ∧ C.tag x = C.tag (C.pick s (C.base x))

open scoped Classical in
theorem masked (s : S) (t : R) (a : Y) (b : Z) (x : Y × Z) (i : I × J) :
    (if C.tag a = C.tag (C.pick s i.1) then (1:K) else 0) *
    (if D.tag b = D.tag (D.pick t i.2) then (1:K) else 0) *
    liftPair C D M x (C.pick s i.1,D.pick t i.2) =
    (if C.allowed s a x.1 ∧ D.allowed t b x.2 then (1:K) else 0) *
    M (C.base x.1,D.base x.2) i := by
  simp only [liftPair,Matrix.of_apply,C.proj,D.proj,Prod.mk.eta]
  by_cases hn : M (C.base x.1,D.base x.2) i = 0
  · simp [hn]
  obtain ⟨he,hf⟩ := hM.2 _ _ hn
  rw [← (C.equiv s _ _).mpr he,← (D.equiv t _ _).mpr hf]
  unfold allowed
  split_ifs <;> first | rfl | solve | simp | grind

end Copies
variable {L E F : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B A' B' S' R' : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, Fintype (A' l)] [∀ l, Fintype (B' l)] [∀ l, Fintype (S' l)] [∀ l, Fintype (R' l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {P : ∀ l, Law (A l)} {Q : ∀ l, Law (B l)}
    {P' : ∀ l, Law (A' l)} {Q' : ∀ l, Law (B' l)}
    (U : ∀ l, Copies (P l) (P' l) (S' l)) (V : ∀ l, Copies (Q l) (Q' l) (R' l))
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}

omit [DecidableEq L] in
theorem lift_nonzero {M : ∀ l, Matrix (A l × B l) (A l × B l) K}
    (hM : ∀ l, PairBlock (P l) (Q l) (M l))
    (j : Labels S' A') (k : Labels R' B') (x : ∀ l, A' l × B' l)
    (hx : act ((family U t j).prod (family V s k))
      (fun e => coeff U t c j e.1 * coeff V s d k e.2)
      (fun l => (U l).liftPair (V l) (M l)) x ≠ 0) :
    act (t.prod s) (fun u => c u.1 * d u.2) M
      (fun l => ((U l).base (x l).1,(V l).base (x l).2)) ≠ 0 := by
  classical
  let mask (l : L) := if (U l).allowed (j.1 l) (j.2 l) (x l).1 ∧
    (V l).allowed (k.1 l) (k.2 l) (x l).2 then (1:K) else 0
  intro hz
  apply hx
  calc
    _ = (∏ l, mask l) * act (t.prod s) (fun u => c u.1 * d u.2) M
        (fun l => ((U l).base (x l).1,(V l).base (x l).2)) := by
      unfold act
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [coeff]
      rw [mul_mul_mul_comm (c e.1),mul_assoc,mul_left_comm (∏ l, mask l),
        ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
      exact congrArg (c e.1 * d e.2 * ·) (prod_congr rfl fun l _ =>
        (U l).masked (V l) (hM l) (j.1 l) (k.1 l) (j.2 l) (k.2 l) (x l)
          ((t.prod s).ix l e))
    _ = 0 := by rw [hz,mul_zero]

omit [Fintype L] [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)] in
theorem product_mean (z : ∀ l, A l × B l → ℝ) (l : L) :
    ((P' l).prod (Q' l)).mean (fun x => z l ((U l).base x.1,(V l).base x.2)) =
      ((P l).prod (Q l)).mean (z l) := by
  rw [Law.prod_mean,Law.prod_mean]
  have h (x : A' l) :
      (Q' l).mean (fun y => z l ((U l).base x,(V l).base y)) =
      (Q l).mean (fun y => z l ((U l).base x,y)) :=
    (V l).proj_mean (fun y => z l ((U l).base x,y))
  simp only [h]
  exact (U l).proj_mean (fun x => (Q l).mean (fun y => z l (x,y)))

variable [∀ l, DecidableEq (A' l)] [∀ l, DecidableEq (B' l)]

theorem of_passive_product
    (h : Passive
      (fun u : Labels S' A' × Labels R' B' => (family U t u.1).prod (family V s u.2))
      (fun u e => coeff U t c u.1 e.1 * coeff V s d u.2 e.2)
      (fun l => (P' l).prod (Q' l))) :
    PairBalance t s c d P Q := by
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  let w := fun l (x : A' l × B' l) => z l ((U l).base x.1,(V l).base x.2)
  have he := h (fun l => (U l).liftPair (V l) (M l))
    (fun l => (U l).lift_det (V l) (hM l)) w b
    (fun u x hx => hb _ (lift_nonzero U V hM u.1 u.2 x hx))
  simpa only [w,product_mean U V z] using he

#print axioms Copies.lift_det
#print axioms lift_nonzero
#print axioms of_passive_product
end
end SmithMixed.Flag
