import SmithWordDetection
import Mathlib.Algebra.BigOperators.Fin

/-! Witnesses at two lengths concatenate, with multiplication of the
certified masses. The argument keeps the two groups of positions separate. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K D : Type} [Field K] [Fintype D] {n m : ℕ}

def joinSlots (a : Slots n × Slots m) : Slots (n+m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr a.1 a.2).trans finSumFinEquiv)

def joinForm (F : Word n D → K) (H : Word m D → K) (x : Word (n+m) D) :=
  F (fun i => x (i.castAdd m)) * H (fun i => x (i.natAdd n))

omit [Fintype D] in
theorem join_shift (F : Word n D → K) (H : Word m D → K)
    (a : Slots n × Slots m) (x : Word (n+m) D) :
    joinForm F H (shift (joinSlots a) x) =
      F (shift a.1 (fun i => x (i.castAdd m))) * H (shift a.2 (fun i => x (i.natAdd n))) := by
  simp [joinForm,shift,joinSlots]

theorem Witness.enlarge {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
    {p : Law D} {F : D → K} {σ : J → Equiv.Perm D} (f : H → J)
    {r : ℝ} (h : Witness p F (fun a => σ (f a)) r) : Witness p F σ r := by
  obtain ⟨A,fa,da,b,B,T,hb,hr,hw,ht⟩ := h
  refine ⟨A,fa,da,b,B,Matrix.of (fun i j => ∑ a : {a // f a = j}, T i a.val),
    hb,hr,hw,fun i j x => ?_⟩
  rw [← ht,← Fintype.sum_fiberwise f (fun a => T j a * B i (σ (f a) x))]
  refine sum_congr rfl fun a _ => ?_
  simp only [of_apply,sum_mul,fun b : {b // f b = a} => b.property]

theorem Witness.append {q : Law D} {F : Word n D → K} {H : Word m D → K}
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : Witness (words n q) F shift r) (hg : Witness (words m q) H shift s) :
    Witness (words (n+m) q) (joinForm F H) shift (r*s) := by
  apply Witness.enlarge joinSlots
  obtain ⟨I,fi,di,b,B,T,hb,hrb,hw,ht⟩ := hf
  obtain ⟨J,fj,dj,c,C,U,hc,hrc,hv,hu⟩ := hg
  refine ⟨I × J,inferInstance,inferInstance,b*c,
    Matrix.of (fun i x => joinForm (B i.1) (C i.2) x),
    Matrix.of (fun i a => T i.1 a.1 * U i.2 a.2),mul_nonneg hb hc,?_,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,mul_mul_mul_comm]
    exact mul_le_mul hrb hrc hs (hr.trans hrb)
  · intro i x hx
    simp only [of_apply,joinForm,mul_ne_zero_iff] at hx
    change b*c ≤ ∏ k, q.w (x k)
    rw [Fin.prod_univ_add]
    exact mul_le_mul (hw _ _ hx.1) (hv _ _ hx.2) hc (hb.trans (hw _ _ hx.1))
  · intro i j x
    have hh := congrArg₂ (· * ·)
      (ht i.1 j.1 (fun k => x (k.castAdd m))) (hu i.2 j.2 (fun k => x (k.natAdd n)))
    rw [Finset.sum_mul_sum] at hh
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hh.trans ?_)
    · refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      simp only [of_apply,join_shift]
      ring
    · by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;>
        simp [hi,hj,Prod.ext_iff,joinForm]

variable {L E I : Type} [Fintype L] [Fintype E] {A : L → Type} [∀ l, Fintype (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

omit [∀ l, Fintype (A l)] in
theorem pairing_append (t : Chart E A) (c : I → E → K)
    (j : Word n I) (k : Word m I) (F : ∀ l, Word n (A l) → K)
    (H : ∀ l, Word m (A l) → K) :
    pairing (tensorChart (n+m) t) (tensorCoeff (n+m) c (Fin.append j k))
      (fun l => joinForm (F l) (H l)) =
    pairing (tensorChart n t) (tensorCoeff n c j) F *
      pairing (tensorChart m t) (tensorCoeff m c k) H := by
  unfold pairing
  rw [← Equiv.sum_comp (Fin.appendEquiv n m),Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  simp only [tensorChart,tensorCoeff,joinForm,prod_mul_distrib,Fin.appendEquiv,
    Equiv.coe_fn_mk,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  ring

def AtLength (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) (n : ℕ) (r : ℝ) :=
  ∃ (j : Word n I) (F : ∀ l, Word n (A l) → K),
    pairing (tensorChart n t) (tensorCoeff n c j) F ≠ 0 ∧
    ∀ l, Witness (words n (p l)) (F l) shift r

theorem AtLength.append {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : AtLength t c p n r) (h' : AtLength t c p m s) : AtLength t c p (n+m) (r*s) := by
  obtain ⟨j,F,hF,hf⟩ := h
  obtain ⟨k,H,hH,hh⟩ := h'
  exact ⟨_,_,(pairing_append t c j k F H).trans_ne (mul_ne_zero hF hH),
    fun l => (hf l).append hr hs (hh l)⟩

theorem AtLength.weaken {r s : ℝ} (h : AtLength t c p n r) (hs : s ≤ r) :
    AtLength t c p n s := by
  obtain ⟨j,F,hF,hf⟩ := h
  refine ⟨j,F,hF,fun l => ?_⟩
  obtain ⟨J,fJ,dJ,b,B,T,hb,hr,hw,ht⟩ := hf l
  exact ⟨J,fJ,dJ,b,B,T,hb,hs.trans hr,hw,ht⟩

theorem AtLength.repeat {r : ℝ} (hr : 0 ≤ r) (h : AtLength t c p n r)
    (k : ℕ) (hk : 0 < k) : AtLength t c p (k*n) (r^k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa
  | succ k _ ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.append (pow_nonneg hr _) hr h

#print axioms Witness.append
#print axioms pairing_append
#print axioms AtLength.repeat
end
end SmithMixed.Flag.Joint
