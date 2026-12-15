import RunCharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace CycleSSSP.Front
open Finset
variable {N n : ℕ} {r a b : Fin N → ℕ}

/-- The release index is the shortest true prefix that supplies an
optimal offer. A comparison partition must respect these releases. -/
def Allowed (r b : Fin N → ℕ) :=
  Monotone b ∧ ∀ i j, i.val < r j → b i < b j

/-- Each noninitial greedy block starts at a missed release for the
preceding block. A vertex before that preceding block is too early. -/
def Stops (r a : Fin N → ℕ) :=
  Monotone a ∧ ∀ j, 0 < a j → ∃ t, t ≤ j ∧ a t = a j ∧
    ∀ i, a i + 1 < a j → i.val < r t

theorem overlap (ga : Stops r a) (ok : Allowed r b) {i j : Fin N}
    (same : b i = b j) : a j ≤ a i+1 := by
  by_contra! h
  obtain ⟨t,le,_,lt⟩ := ga.2 j (by omega)
  exact (ok.2 i t (lt i h)).not_ge ((ok.1 le).trans same.ge)

def fiber (a : Fin N → ℕ) (u : ℕ) :=
  univ.filter (fun i => a i = u)

/-- A piece of one comparison block lying within greedy block u. -/
theorem piece {d p u : ℕ} {cost : ℕ → ℕ} (size : n ≤ p*2^d)
    (minimal : ∀ j, j < cost u → (fiber a u).card * 2^j < n)
    (s : Finset (Fin N)) (incl : ∀ i ∈ s, a i = u) :
    ∑ i ∈ s, (cost (a i)+1) ≤ s.card*(d+1)+p := by
  have sub : s ⊆ fiber a u := fun i h => mem_filter.mpr ⟨mem_univ _,incl i h⟩
  have step := Runs.one_charge (k:=s.card) (a:=cost u) size
    (fun j lt => lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card sub))
      (minimal j lt)) 0
  rw [sum_const_nat (m:=cost u+1) (fun i hi => by rw [incl i hi])]
  simpa using step

theorem one_block (ga : Stops r a) (ok : Allowed r b)
    {cost : ℕ → ℕ} (minimal : ∀ u j, j < cost u → (fiber a u).card * 2^j < n)
    (v d : ℕ) (size : n ≤ (fiber b v).card * 2^d)
    (some : (fiber b v).Nonempty) :
    ∑ i ∈ fiber b v, (cost (a i)+1) ≤ (fiber b v).card*(d+3) := by
  obtain ⟨i,hi,low⟩ := exists_min_image (fiber b v) a some
  have high (j : Fin N) (hj : j ∈ fiber b v) : a j ≤ a i+1 :=
    overlap ga ok ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  let p := fun j => a j = a i
  have c := piece size (minimal (a i)) ((fiber b v).filter p)
    (fun _ h => (mem_filter.mp h).2)
  have e := piece size (minimal (a i+1)) ((fiber b v).filter (fun j => ¬p j))
    (fun j h => by
      obtain ⟨hj,ne⟩ := mem_filter.mp h
      have := low j hj
      have := high j hj
      unfold p at ne
      omega)
  rw [← sum_filter_add_sum_filter_not (fiber b v) p]
  apply (Nat.add_le_add c e).trans
  have z := card_filter_add_card_filter_not (s:=fiber b v) p
  nlinarith [congrArg (fun x => x*(d+1)) z]

/-- At most two extra binary digits per vertex compared with any
allowed partition, even one chosen with the true answers in hand. -/
theorem near_best (ga : Stops r a) (ok : Allowed r b)
    {cost refCost : ℕ → ℕ}
    (minimal : ∀ u j, j < cost u → (fiber a u).card * 2^j < n)
    (covers : ∀ v, (fiber b v).Nonempty → n ≤ (fiber b v).card * 2^(refCost v)) :
    ∑ i, (cost (a i)+1) ≤ ∑ i, (refCost (b i)+3) := by
  have image : ∀ i ∈ (univ : Finset (Fin N)), b i ∈ univ.image b :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to image (fun i => cost (a i)+1),
      ← sum_fiberwise_of_maps_to image (fun i => refCost (b i)+3)]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨i,hi,eq⟩ := mem_image.mp hv
  have ne : (fiber b v).Nonempty := ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
  apply (one_block ga ok minimal v (refCost v) (covers v ne) ne).trans
  exact le_of_eq (sum_const_nat (fun j hj => by rw [(mem_filter.mp hj).2])).symm

#print axioms overlap
#print axioms piece
#print axioms one_block
#print axioms near_best
end CycleSSSP.Front
