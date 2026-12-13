import SmithOblique
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Reflection of flag balance by both factors. In particular, adjoining
a shared label of any law on at least two legs preserves and reflects
balance despite arbitrary mixing of its coordinates with the other tensor. -/

namespace SmithMixed.Flag
open Price Matrix Finset
open scoped Kronecker
noncomputable section

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem adapted_kron {p : Law I} {r : Law J} {M : Matrix I I K} {N : Matrix J J K}
    (hm : Adapted p M) (hn : Adapted r N) : Adapted (p.prod r) (M ⊗ₖ N) := by
  refine ⟨?_,fun i j h => ?_⟩
  · rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hm.1) (pow_ne_zero _ hn.1)
  · obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
    exact mul_le_mul (hm.2 _ _ h1) (hn.2 _ _ h2) (r.nn _) (p.nn _)

variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {q : Law E}
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}

omit [∀ l, Fintype (A l)] [∀ l, Fintype (B l)] in
theorem act_kron (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (M : ∀ l, Matrix (A l) (A l) K) (N : ∀ l, Matrix (B l) (B l) K)
    (x : ∀ l, A l × B l) :
    act (t.prod s) (fun u => c u.1*d u.2) (fun l => M l ⊗ₖ N l) x =
      act t c M (fun l => (x l).1) * act s d N (fun l => (x l).2) := by
  simp only [act,Fintype.sum_prod_type, Chart.prod,kroneckerMap_apply,
    prod_mul_distrib, Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  ring

variable [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]

theorem reflects (hb : FlagBalance (t.prod s) (fun u => c u.1*d u.2) (paired p r)) :
    FlagBalance t c p ∧ FlagBalance s d r := by
  constructor
  · intro M hm
    have hh := hb (fun l => M l ⊗ₖ 1)
      (fun l => adapted_kron (hm l) (block_identity (r l)).adapted)
    apply carries_iff.mpr
    intro z b hz
    have hh' := hh.test (fun l j => z l j.1) b
      (fun x hx => hz (fun l => (x l).1) (by
        rw [act_kron] at hx
        exact (mul_ne_zero_iff.mp hx).1))
    simpa only [paired,Law.prod_mean,Law.mean_const] using hh'
  · intro N hn
    have hh := hb (fun l => 1 ⊗ₖ N l)
      (fun l => adapted_kron (block_identity (p l)).adapted (hn l))
    apply carries_iff.mpr
    intro z b hz
    have hh' := hh.test (fun l j => z l j.2) b
      (fun x hx => hz (fun l => (x l).2) (by
        rw [act_kron] at hx
        exact (mul_ne_zero_iff.mp hx).2))
    simpa only [paired,Law.prod_mean,Law.mean_const] using hh'

theorem maximal_iff {g : ∀ l, A l → ℝ} (hm : ∀ l, q.map (t.ix l) = p l)
    (hi : ∀ l, Function.Injective (g l)) (hx : Maximal t q g)
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) ↔ FlagBalance s d r :=
  ⟨fun h => (reflects h).2, maximal_product hm hi hx hc⟩

/-- Two legs reading the same complete label suffice. Other legs may
read arbitrary functions of that label. -/
theorem copy_iff (hm : ∀ l, q.map (t.ix l) = p l)
    {i j : L} (hne : i ≠ j) (hi : Function.Injective (t.ix i))
    (hj : Function.Injective (t.ix j))
    (hc : ∀ e, 0 < q.w e → c e ≠ 0) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) ↔ FlagBalance s d r := by
  have hex : ∃ f : E → ℝ, Function.Injective f :=
    ⟨fun e => ((Fintype.equivFin E e).val : ℝ), fun e f h =>
      (Fintype.equivFin E).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))⟩
  obtain ⟨f,hf⟩ := hex
  let val (l : L) (x : A l) : ℝ :=
    ∑ e, if t.ix l e = x then (if l = j then -f e else f e) else 0
  have hv (l : L) (h : Function.Injective (t.ix l)) (e : E) :
      val l (t.ix l e) = if l = j then -f e else f e := by
    unfold val
    rw [sum_eq_single e]
    · simp
    · exact fun y _ hy => ite_eq_right (h.ne hy)
    · simp
  choose k hk ho using fun l => refine_order (val l)
  let g (l : L) (x : A l) := (k l x : ℝ)
  have hg (l : L) : Function.Injective (g l) :=
    (Nat.cast_injective (R := ℝ)).comp (hk l)
  refine maximal_iff hm hg ?_ hc
  intro e _ y h
  have hh (l : L) : val l (t.ix l e) ≤ val l (t.ix l y) :=
    le_of_not_gt fun h' => (Nat.cast_lt (α := ℝ) |>.mpr (ho l _ _ h')).not_ge (h l)
  apply hf
  have hi' := hh i
  have hj' := hh j
  rw [hv i hi, hv i hi, ite_eq_right hne, ite_eq_right hne] at hi'
  rw [hv j hj, hv j hj, ite_eq_left rfl, ite_eq_left rfl, neg_le_neg_iff] at hj'
  exact le_antisymm hj' hi'

#print axioms reflects
#print axioms maximal_iff
#print axioms copy_iff
end
end SmithMixed.Flag
