import GrowthGridGroup
import GrowthGridBoxes

/-! No spacing or shape assumptions on the nested real or complex grid. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}
variable {G τ : Type*} [Fintype G] [Fintype τ] {u : G → K → K → K}

theorem rate (ha : 2 ≤ A.card) (hs : A ⊆ S) (hn : S.card < 2*A.card)
    (hw : d < A.card) (hu : groups S A d u) (hp : 0 ≤ a)
    {z : G → K → ℝ} (hz : ∀ i ∈ A, ∀ g, limited S A (A.card-1) i (u g i) (z g i))
    (hb : ∀ i ∈ A, ∑ g, z g i ≤ a) :
    (2:ℝ)^(A.card / 8464) ≤ 128*(65^d*a)^2 := by
  obtain ⟨ε,i,k,T,he,hi,hk,hne,hd,hf,ht,hclose,hc⟩ := boxes ha
  have ht' : T ⊆ rest S i k := by
    intro j hj
    exact mem_erase.mpr ⟨(hclose j hj).1,mem_erase.mpr ⟨(hclose j hj).2.1,hs (ht hj)⟩⟩
  have hh := rest_card (hs hi) (hs hk) hne
  have hm : T.card ≤ A.card-1 := by
    have h : T ⊆ A.erase i := fun j hj => mem_erase.mpr ⟨(hclose j hj).1,ht hj⟩
    exact (card_le_card h).trans_eq (card_erase_of_mem hi)
  have h1 (r : ℕ) (hr : r < A.card-1) := collected hs hi hk hne he (fun j hj => hd j hj k hk) hw hu (hz i hi) (hb i hi) hr
  have h2 (r : ℕ) (hr : r < A.card-1) := collected hs hk hi hne.symm he (fun j hj => hd j hj i hi) hw hu (hz k hk) (hb k hk) hr
  rw [rest_rev S k i] at h2
  have h3 := compare he hf ht' (fun j hj => (hclose j hj).2.2)
    (by omega) hm (by positivity : 0 ≤ 65^d*a) h1 h2
  have hu' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show A.card/8464 ≤ T.card+1 by omega)
  rw [pow_succ] at hu'
  linarith only [hu',h3]

#print axioms rate
end
end GrowthGrid
