import SmithFlagIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Block repetition with passive copy labels. A selection picks one
whole copy of each original probability block. -/
namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

variable {K I Y S : Type} [Field K] [Fintype I] [Fintype Y] [Fintype S]

structure Copies (p : Law I) (q : Law Y) (S : Type) [Fintype S] where
  base : Y → I
  pick : S → I → Y
  tag : Y → ℝ
  law : Law S
  proj : ∀ s i, base (pick s i) = i
  equiv : ∀ s i j, tag (pick s i) = tag (pick s j) ↔ p.w i = p.w j
  whole : ∀ s i x, tag x = tag (pick s i) → pick s (base x) = x
  cover : ∀ x, ∃ s, pick s (base x) = x
  mean : ∀ z, q.mean z = law.mean (fun s => p.mean (z ∘ pick s))

namespace Copies
variable {p : Law I} {q : Law Y} (C : Copies p q S)

theorem inj (s : S) : Function.Injective (C.pick s) :=
  Function.LeftInverse.injective (C.proj s)

theorem proj_mean (z : I → ℝ) : q.mean (z ∘ C.base) = p.mean z := by
  rw [C.mean]
  simp only [Function.comp_def,C.proj,Law.mean_const]

def cut (N : Matrix Y Y K) (s : S) : Matrix I I K :=
  Matrix.of fun i j => if p.w i = p.w j then N (C.pick s i) (C.pick s j) else 0

def same (N : Matrix Y Y K) : Matrix Y Y K :=
  Matrix.of fun x y => if C.tag x = C.tag y then N x y else 0

variable [DecidableEq I] [DecidableEq Y]

omit [DecidableEq I] in
theorem det_same {N : Matrix Y Y K} (h : ∀ i j, N i j ≠ 0 → C.tag i ≤ C.tag j) :
    (C.same N).det = N.det := by
  classical
  rw [det_apply,det_apply]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hn : ∀ i, N (σ i) i ≠ 0
  · have he := perm_eq C.tag σ (fun i => h _ _ (hn i))
    simp only [same,Matrix.of_apply,he,ite_true]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hz : C.same N (σ i) i = 0 := by simp [same,hi]
    rw [prod_eq_zero (f := fun j => C.same N (σ j) j) (mem_univ i) hz,
        prod_eq_zero (f := fun j => N (σ j) j) (mem_univ i) hi]

theorem cut_block {N : Matrix Y Y K} (hd : N.det ≠ 0)
    (h : ∀ i j, N i j ≠ 0 → C.tag i ≤ C.tag j) (s : S) :
    Block p (C.cut N s) := by
  refine ⟨?_,fun i j he => by by_contra hn; exact he (by simp [cut,hn])⟩
  let G := C.same N
  have hg : G.det ≠ 0 := by rwa [show G.det = _ from C.det_same h]
  apply det_ne_zero_of_left_inverse (B := G⁻¹.submatrix (C.pick s) (C.pick s))
  ext i j
  have he := congrArg (fun M => M (C.pick s i) (C.pick s j))
    (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hg))
  simp only [Matrix.mul_apply,Matrix.one_apply,(C.inj s).eq_iff] at he
  rw [Matrix.mul_apply,Matrix.one_apply,← he]
  apply Fintype.sum_of_injective (C.pick s) (C.inj s)
  · intro y hy
    have hne : C.tag y ≠ C.tag (C.pick s j) := fun h' => hy ⟨C.base y,C.whole s j y h'⟩
    simp [G,same,hne]
  · intro k
    simp only [cut,Matrix.of_apply,Matrix.submatrix_apply,G,same,C.equiv]

omit [DecidableEq I] [DecidableEq Y] in
theorem exists_low (z : Y → ℝ) : ∃ s, p.mean (z ∘ C.pick s) ≤ q.mean z := by
  classical
  have hn : (univ : Finset S).Nonempty := by
    by_contra h
    have hh := C.law.total
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
    exact zero_ne_one hh
  obtain ⟨s,_,hs⟩ := exists_min_image univ (fun j => p.mean (z ∘ C.pick j)) hn
  rw [C.mean]
  exact ⟨s,(C.law.mean_const _).symm.le.trans (C.law.mean_mono fun j _ => hs j (mem_univ _))⟩

end Copies

variable {L E : Type} [Fintype L] [DecidableEq L] [Fintype E]
    {A B R : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)] [∀ l, Fintype (R l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}
    (C : ∀ l, Copies (p l) (q l) (R l))

abbrev Labels (R B : L → Type) := (∀ l, R l) × (∀ l, B l)

def family (t : Chart E A) (u : Labels R B) : Chart E B where
  ix l e := (C l).pick (u.1 l) (t.ix l e)
  c := t.c

def coeff (t : Chart E A) (c : E → K) (u : Labels R B) (e : E) :=
  c e * ∏ l, if (C l).tag (u.2 l) = (C l).tag ((C l).pick (u.1 l) (t.ix l e))
    then (1:K) else 0

def Passive {J : Type} (t : J → Chart E A) (c : J → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K, (∀ l, (M l).det ≠ 0) →
    ∀ (z : ∀ l, A l → ℝ) (b : ℝ),
      (∀ j x, act (t j) (c j) M x ≠ 0 → b ≤ ∑ l, z l (x l)) →
      b ≤ ∑ l, (p l).mean (z l)

omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)] in
theorem family_at (t : Chart E A) (c : E → K) (M : ∀ l, Matrix (B l) (B l) K)
    (u : ∀ l, R l) (x : ∀ l, A l) :
    let y := fun l => (C l).pick (u l) (x l)
    act (family C t (u,y)) (coeff C t c (u,y)) M y =
      act t c (fun l => (C l).cut (M l) (u l)) x := by
  intro y
  refine sum_congr rfl fun e _ => ?_
  unfold coeff
  rw [mul_assoc,← prod_mul_distrib]
  refine congrArg (c e * ·) (prod_congr rfl fun l _ => ?_)
  simp only [family,y,Copies.cut,Matrix.of_apply,(C l).equiv,ite_mul,one_mul,zero_mul]

/-- Every block-balanced table yields a fully balanced passive family
for uniform expanded marginals. Passive labels isolate a chosen copy
at each leg. Arbitrary changes are handled by test-weight row elimination. -/
theorem repeat_balance {t : Chart E A} {c : E → K}
    (hu : ∀ l i j, (q l).w i = (q l).w j) (h : BlockBalance t c p) :
    Passive (family C t) (coeff C t c) q := by
  intro M hM z b hb
  have ha (l : L) : Adapted (q l) (M l) := ⟨hM l,fun i j _ => (hu l i j).le⟩
  choose N σ hs hz hd he using fun l => split (ha l) (z l) (C l).tag
    (fun i j hlt => ((hu l i j).not_lt hlt).elim)
  let w := fun l i => z l (σ l i)
  choose u hlow using fun l => (C l).exists_low (w l)
  have hc := h (fun l => (C l).cut (N l * M l) (u l))
    (fun l => (C l).cut_block (hd l) (he l) (u l))
  have hl (l : L) : (q l).mean (w l) = (q l).mean (z l) :=
    (Law.mean_map _ _ _).symm.trans (congrArg (fun r => r.mean (z l))
      (law_perm (q l) (σ l) (hs l)))
  refine (hc.test (fun l => w l ∘ (C l).pick (u l)) b ?_).trans
    (sum_le_sum fun l _ => (hlow l).trans_eq (hl l))
  intro x hx
  let y := fun l => (C l).pick (u l) (x l)
  apply test_change (hb (u,y)) hz y
  exact (family_at C t c (fun l => N l * M l) u x).symm ▸ hx

#print axioms Copies.cut_block
#print axioms repeat_balance
end
end SmithMixed.Flag
