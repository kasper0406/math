import GrowthGridProbe

/-! Sparse group equations for all left inputs and all nonconstant
monomials on the right, with weights shared across degrees. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}
variable {G τ : Type*} [Fintype G] [Fintype τ] {u : G → K → K → K}

def groups (S A : Finset K) (d : ℕ) (u : G → K → K → K) :=
  ∀ i ∈ A, (∀ k ∈ A, i ≠ k → ∑ g, u g i k = 1) ∧
    ∀ g, ∃ H ⊆ S.erase i, H.card ≤ d+1 ∧ ∀ j ∈ S.erase i, j ∉ H → u g i j = 0

def output (S : Finset K) (i : K) (v : K → K) (P : K[X]) (r : ℕ) :=
  ∑ j ∈ S.erase i, v j * jet S i j r * eval j P

def limited (S A : Finset K) (n : ℕ) (i : K) (v : K → K) (z : ℝ) :=
  0 ≤ z ∧ ∀ r < n, ∀ P : K[X], P.natDegree < A.card →
    ∀ R : ℝ, 0 ≤ R → (∀ j ∈ A, ‖eval j P‖ ≤ R) → ‖output S i v P r‖ ≤ z * R

omit [Fintype G] in
theorem single (hi : i ∈ S) (hne : i ≠ k) (he : 0 < ε)
    (hd : ∀ j ∈ A, ‖j-k‖ ≤ 64*ε) (hw : d < A.card)
    (hs : H ⊆ S.erase i) (hh : H.card ≤ d+1) (hm : k ∈ H) {v : K → K}
    (hv : ∀ j ∈ S.erase i, j ∉ H → v j = 0)
    (hz : limited S A n i v a) (hr : m < n) :
    ‖v k‖ * ‖(segment (rest S i k) i k).coeff m‖ ≤
      a * (65^d * weight ε (rest S i k) k) := by
  let J := H.erase k
  have hj : J.card ≤ d := by unfold J; rw [card_erase_of_mem hm]; omega
  have hj' : J ⊆ rest S i k := by
    rw [rest_rev]
    intro j h
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,hs (mem_erase.mp h).2⟩
  have h0 := hz.2 m hr (isolate J) ((degree_isolate _).trans_lt (by omega))
    (budget ε J k) (by unfold budget; exact prod_nonneg fun _ _ => by positivity)
    (fun j h => isolate_bound J (hd j h))
  have ho : output S i v (isolate J) m = v k * jet S i k m * eval k (isolate J) := by
    rw [output,sum_eq_single k]
    · intro j h hjk
      by_cases hg : j ∈ H
      · rw [isolate_zero (mem_erase.mpr ⟨hjk,hg⟩),mul_zero]
      rw [hv j h hg,zero_mul,zero_mul]
    exact fun h => (h (hs hm)).elim
  rw [ho,norm_mul,norm_mul] at h0
  have hp := isolate_pos (show k ∉ J from notMem_erase _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [← jet_mul hi hne,norm_mul]
  have h1 := mul_le_mul_of_nonneg_right h0 (norm_nonneg (∏ j ∈ rest S i k, (k-j)))
  have h2 := mul_le_mul_of_nonneg_left (compensate he hj' hj k) hz.1
  unfold J at *
  linarith only [h1,h2]

theorem collected (hs : A ⊆ S) (hi : i ∈ A) (hk : k ∈ A) (hne : i ≠ k)
    (he : 0 < ε) (hd : ∀ j ∈ A, ‖j-k‖ ≤ 64*ε) (hw : d < A.card)
    (hu : groups S A d u) {z : G → ℝ}
    (hz : ∀ g, limited S A n i (u g i) (z g)) (hb : ∑ g, z g ≤ a) (hr : m < n) :
    ‖(segment (rest S i k) i k).coeff m‖ ≤ (65^d * a) * weight ε (rest S i k) k := by
  have hh := norm_sum_le (univ : Finset G) (fun g => u g i k)
  rw [(hu i hi).1 k hk hne,norm_one] at hh
  refine (le_mul_of_one_le_left (norm_nonneg _) hh).trans ?_
  have hp := mul_nonneg (by positivity : 0 ≤ (65:ℝ)^d)
    (weight_pos he (rest S i k) k).le
  rw [mul_assoc,mul_left_comm (65^d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun g _ => ?_
  obtain ⟨H,hH,hc,hv⟩ := (hu i hi).2 g
  by_cases hm : k ∈ H
  · exact single (hs hi) hne he hd hw hH hc hm hv (hz g) hr
  rw [hv k (mem_erase.mpr ⟨hne.symm,hs hk⟩) hm,norm_zero,zero_mul]
  exact mul_nonneg (hz g).1 hp

#print axioms single
#print axioms collected
end
end GrowthGrid
