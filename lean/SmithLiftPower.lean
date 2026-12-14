import SmithLiftAppend

/-! A single covariant block evaluated on the input tensor can be
iterated in the same coefficient algebra at all lengths. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {L K R E I : Type} [Field K] [Ring R] [Algebra K R] [Fintype E] [Fintype I]
    {A : L → Type} {n m : ℕ}

abbrev Regular (n : ℕ) (A : L → Type) := Grid (fun _ => n) A
abbrev ArrayForm (I : Type) (n : ℕ) (A : L → Type) (R : Type) := Word n I → Regular n A → R

def insertData (t : Chart E A) (c : I → E → K) (j : Word n I) (F : Regular n A → R) :=
  ∑ e, tensorCoeff n c j e • F (fun l => (tensorChart n t).ix l e)

def contract (t : Chart E A) (c : I → E → K) (F : ArrayForm I n A R) :=
  ∑ j, insertData t c j (F j)

def combine (F : ArrayForm I n A R) (G : ArrayForm I m A R) : ArrayForm I (n+m) A R :=
  fun j => splice (F (fstW j)) (G (sndW j))

omit [Fintype I] in
theorem insertData_splice (t : Chart E A) (c : I → E → K) (j : Word n I) (k : Word m I)
    (F : Regular n A → R) (G : Regular m A → R) :
    insertData t c (Fin.append j k) (splice F G) =
      insertData t c j F * insertData t c k G := by
  unfold insertData
  rw [← Equiv.sum_comp (Fin.appendEquiv n m),Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
  simp only [tensorChart,tensorCoeff,Fin.appendEquiv,Equiv.coe_fn_mk,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,splice,smul_mul_assoc,
    mul_smul_comm,smul_smul]
  unfold front back fstW sndW
  rw [mul_comm]
  simp only [Fin.append_left, Fin.append_right]

theorem contract_combine (t : Chart E A) (c : I → E → K)
    (F : ArrayForm I n A R) (G : ArrayForm I m A R) :
    contract t c (combine F G) = contract t c F * contract t c G := by
  unfold contract
  rw [← Equiv.sum_comp (Fin.appendEquiv n m),Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,combine,fstW_append,sndW_append,insertData_splice]

variable [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {C : Changes K R A} {f : ∀ l, A l → ℕ} {t : Chart E A}
    {c : I → E → K} {p : ∀ l, Law (A l)} {r s : R}

def Realizes (C : Changes K R A) (f : ∀ l, A l → ℕ) (t : Chart E A)
    (c : I → E → K) (p : ∀ l, Law (A l)) (n : ℕ) (r : R) :=
  ∃ (d : ∀ l, A l → ℕ) (F : ArrayForm I n A R),
    (∀ l i, (d l i : ℝ) = n * (p l).w i) ∧ (∀ j, Cov C f d (F j)) ∧ contract t c F = r

theorem Realizes.mul (hF : Realizes C f t c p n r) (hG : Realizes C f t c p m s) :
    Realizes C f t c p (n+m) (r*s) := by
  obtain ⟨d,F,hd,hf,hc⟩ := hF
  obtain ⟨b,G,hb,hg,he⟩ := hG
  refine ⟨fun l i => d l i + b l i,combine F G,fun l i => ?_,
    fun j => (hf (fstW j)).splice (hg (sndW j)),?_⟩
  · rw [Nat.cast_add,Nat.cast_add,add_mul,hd,hb]
  rw [contract_combine,hc,he]

theorem Realizes.pow (h : Realizes C f t c p n r) (k : ℕ) (hk : 0 < k) :
    Realizes C f t c p (k*n) (r^k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa
  | succ k _ ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul h

#print axioms contract_combine
#print axioms Realizes.pow
end
end SmithMixed.Flag.Joint.Highest
