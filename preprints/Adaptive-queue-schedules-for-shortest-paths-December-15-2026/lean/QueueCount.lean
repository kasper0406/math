import QueueCharge
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace QueueChain
open Finset
open scoped Classical
variable {r h K : ℕ}

abbrev Order (r : ℕ) := Equiv.Perm (Fin r)
abbrev Family (r h : ℕ) := Fin h → Order r

def before (o π : Order r) (i : Fin r) :=
  (Iio (π i)).filter (fun a => o i ≤ o (π.symm a))

def digit (o π : Order r) (i : Fin r) := (before o π i).card

theorem digit_bound (o π : Order r) (i : Fin r) : digit o π i < r := by
  apply lt_of_le_of_lt (card_filter_le _ _)
  rw [Fin.card_Iio]
  exact (π i).isLt

theorem digit_lt {o π ρ : Order r} {i : Fin r}
    (eq : ∀ j, o j < o i → π j = ρ j) (lt : π i < ρ i) :
    digit o π i < digit o ρ i := by
  have avail {x} (hx : o i ≤ o (π.symm x)) : o i ≤ o (ρ.symm x) := by
    by_contra! h
    have e := eq _ h
    rw [Equiv.apply_symm_apply] at e
    have k : π.symm x = ρ.symm x := (π.symm_apply_eq.mpr e.symm)
    exact h.not_ge (k ▸ hx)
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro j hj
    obtain ⟨le,ha⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Iio.mpr ((mem_Iio.mp le).trans lt),avail ha⟩
  · intro sub
    have hm : π i ∈ before o ρ i := mem_filter.mpr ⟨mem_Iio.mpr lt,avail (by simp)⟩
    exact (lt_irrefl _) (mem_Iio.mp (mem_filter.mp (sub hm)).1)

theorem digit_inj (o : Order r) : Function.Injective (digit o) := by
  intro π ρ eq
  apply Equiv.ext
  have step (k : ℕ) : ∀ i, (o i).val = k → π i = ρ i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      have prior : ∀ j, o j < o i → π j = ρ j :=
        fun j hj => ih (o j).val (by rw [← hi]; exact hj) _ rfl
      rcases lt_trichotomy (π i) (ρ i) with lt|same|gt
      · exact ((digit_lt prior lt).ne (congrFun eq i)).elim
      · exact same
      · exact ((digit_lt (fun j hj => (prior j hj).symm) gt).ne (congrFun eq.symm i)).elim
  exact fun i => step _ i rfl

def big (o π : Family r h) (K : ℕ) (i : Fin r) (j : ℕ) : Prop :=
  ∃ t : Fin h, t.val = j ∧ K ≤ digit (o t) (π t) i

def behind (o : Family r h) (K : ℕ) (i : Fin r) (j : ℕ) : Prop :=
  ∃ t : Fin h, t.val = j ∧ r ≤ (o t i).val + K

theorem behind_sum (o : Family r h) (K : ℕ) :
    (∑ i, toll (behind o K i) h) ≤ h*K := by
  simp only [toll]
  rw [sum_comm]
  apply le_trans _ (show (∑ _j ∈ range h, K) ≤ h*K by simp)
  apply sum_le_sum
  intro j hj
  let t : Fin h := ⟨j,mem_range.mp hj⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let S := univ.filter (fun i => behind o K i j)
  let f (i : Fin r) := (o t i).val+K-r
  have inj : Set.InjOn f S := by
    have ge (i) (hi : i ∈ S) : r ≤ (o t i).val+K := by
      obtain ⟨z,hz,hge⟩ := (mem_filter.mp hi).2
      have et : z = t := Fin.ext hz
      rwa [← et]
    intro x hx y hy he
    apply (o t).injective
    apply Fin.ext
    have h1 := ge _ hx
    have h2 := ge _ hy
    unfold f at he
    omega
  have sub : S.image f ⊆ range K := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨z,_,he⟩ := (mem_filter.mp hv).2
    rw [mem_range]
    unfold f
    omega
  have hc := card_le_card sub
  rw [card_range,card_image_iff.mpr inj] at hc
  exact hc

def Fits (o π : Family r h) (K W : ℕ) : Prop :=
  ∃ w : Fin r → ℕ, (∑ i, w i) ≤ W ∧
    ∀ i, Service h (big o π K i) (behind o K i) (start (2*h)) (w i)

theorem paid (o π : Family r h) {K W : ℕ} (p : Fits o π K W) :
    h * (∑ i, toll (big o π K i) h) ≤ 16*W+r*(h*(h/16))+h*h*(h*K) := by
  obtain ⟨w,hw,services⟩ := p
  have a := sum_le_sum (s := univ) (fun i _ => service_budget (services i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,← mul_sum,← mul_sum,card_univ, Fintype.card_fin,nsmul_eq_mul] at a
  exact a.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _) (Nat.mul_le_mul_left _ (behind_sum o K)))

abbrev Cell (r h : ℕ) := Fin r × Fin h

noncomputable def mask (o π : Family r h) (K : ℕ) : Finset (Cell r h) :=
  univ.filter (fun z => K ≤ digit (o z.2) (π z.2) z.1)

theorem mask_count (o π : Family r h) (K : ℕ) :
    (mask o π K).card = ∑ i, toll (big o π K i) h := by
  have eq (i : Fin r) (j : Fin h) : big o π K i j.val ↔ K ≤ digit (o j) (π j) i := by
    constructor
    · rintro ⟨k,hk,hb⟩
      rwa [← (show k=j from Fin.ext hk)]
    · exact fun hb => ⟨_,rfl,hb⟩
  unfold mask
  have boole (p : Cell r h → Prop) [DecidablePred p] : (univ.filter p).card =
      ∑ z, if p z then (1:ℕ) else 0 := by rw [← sum_filter]; simp
  rw [boole, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  unfold toll
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [eq]

theorem class_bound (o : Family r h) (K R : ℕ) (fact : r = R*K)
    (s : Finset (Cell r h)) (A : Finset (Family r h))
    (ok : ∀ π ∈ A, mask o π K = s) :
    A.card ≤ R^s.card * K^(r*h) := by
  let cap (z : Cell r h) := if z ∈ s then r else K
  let code (π : A) (z : Cell r h) : Fin (cap z) :=
    ⟨digit (o z.2) (π.val z.2) z.1,by
      unfold cap
      split
      · exact digit_bound _ _ _
      · next h0 =>
          by_contra! h1
          apply h0
          rw [← ok _ π.property]
          exact mem_filter.mpr ⟨mem_univ _,h1⟩⟩
  have inj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    funext j
    apply digit_inj (o j)
    funext i
    exact congrArg Fin.val (congrFun he (i,j))
  have hc := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  have eq (z : Cell r h) : cap z = (if z ∈ s then R else 1)*K := by
    unfold cap
    split <;> simp [fact]
  simp only [Fintype.card_fin,eq,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,
    card_univ,Fintype.card_prod,Cell] at hc
  exact hc

theorem leaf_bound (o : Family r h) {K W B R : ℕ} (fact : r = R*K) (hr : 0 < R)
    (hh : 0 < h) (time : 16*W+r*(h*(h/16))+h*h*(h*K) ≤ h*B)
    (A : Finset (Family r h)) (ok : ∀ π ∈ A, Fits o π K W) :
    A.card ≤ 2^(r*h) * (R^B * K^(r*h)) := by
  let f (s : Finset (Cell r h)) := A.filter (fun π => mask o π K = s)
  have covers : A ⊆ univ.biUnion f :=
    fun π hπ => mem_biUnion.mpr ⟨mask o π K,mem_univ _,mem_filter.mpr ⟨hπ,rfl⟩⟩
  apply (card_le_card covers).trans
  apply (card_biUnion_le).trans
  have cap (s) : (f s).card ≤ R^B * K^(r*h) := by
    by_cases ne : (f s).Nonempty
    · obtain ⟨π,hπ⟩ := ne
      obtain ⟨mem,eq⟩ := mem_filter.mp hπ
      have small : s.card ≤ B := by
        rw [← eq, mask_count]
        exact Nat.le_of_mul_le_mul_left ((paid o π (ok _ mem)).trans time) hh
      exact (class_bound o K R fact s (f s) (fun _ hx => (mem_filter.mp hx).2)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr small))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have g := sum_le_sum (s := univ) (fun s _ => cap s)
  simpa [Cell] using g

#print axioms digit_inj
#print axioms behind_sum
#print axioms paid
#print axioms leaf_bound
end QueueChain
