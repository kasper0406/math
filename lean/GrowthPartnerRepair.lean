import GrowthPartnerCost

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype τ]

def Test (x y : τ → V) (s : Finset τ) (d : ℝ) : Prop :=
  ∀ u v : τ → V,
    7/8*d*q ≤ d*((table u).rank + ((table v).rank:ℝ)) +
      ∑ t ∈ s, min d (‖x t-u t‖ * ‖y t-v t‖)

theorem repair (x y : τ → V) (s : Finset τ) {d : ℝ} (hd : 0 ≤ d)
    (h : ‖batch x y s + (d:𝕜) • (1:M)‖ ≤ Real.sqrt q * (d/8)) :
    Test x y s d := by
  intro u v
  let K := batch u y s + batch (x-u) v s
  have he : K + batch (x-u) (y-v) s = batch x y s := by
    simp only [K,batch,← sum_add_distrib,Pi.sub_apply,transpose_sub]
    apply sum_congr rfl
    intro t _
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hr := rank_left v (x-u) s
  rw [← batch_swapped,rank_transpose] at hr
  have hk : (K.rank:ℝ) ≤ (table u).rank + ((table v).rank:ℝ) := by
    exact_mod_cast (GrowthSpill.rank_add _ _).trans (Nat.add_le_add (rank_left u y s) hr)
  exact (clip K (x-u) (y-v) s hd (by rwa [he])).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hk hd) _)

omit [DecidableEq J] in
theorem Test.one {x y : τ → V} {s : Finset τ} {d : ℝ} (h : Test x y s d) (v : τ → V) :
    7/8*d*q ≤ d*(table v).rank + ∑ t ∈ s, ‖x t‖ * ‖y t-v t‖ := by
  have hp := h 0 v
  rw [show table (0 : τ → V) = 0 by rfl,rank_zero,Nat.cast_zero,zero_add] at hp
  simp only [Pi.zero_apply,sub_zero] at hp
  exact hp.trans (add_le_add_right (sum_le_sum fun _ _ => min_le_right _ _) _)

#print axioms repair

end
end GrowthPartner
