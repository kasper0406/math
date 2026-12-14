import GrowthPackingGrowth

/-! A uniform extrapolation bound for small subsets of an integer grid. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

theorem spaced (S : Finset ℕ) (k : ℕ) (hk : k ∉ S) :
    S.card.factorial ≤ 2^S.card * ∏ j ∈ S, sep k j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with hs|hs
    · simp [hs]
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image (sep k) hs
    have hc : S.card ≤ 2 * sep k j := by
      have he : insert k S ⊆ Icc (k-sep k j) (k+sep k j) := by
        intro a ha
        rw [mem_Icc]
        rcases mem_insert.mp ha with h|h
        · omega
        have h1 := hmax a h
        unfold sep at *
        omega
      have ht := card_le_card he
      rw [card_insert_of_notMem hk,Nat.card_Icc] at ht
      omega
    have hh := ih (S.erase j) (erase_ssubset hj) (fun h => hk (mem_erase.mp h).2)
    have h1 := Nat.mul_le_mul hc hh
    have hc' : S.card = (S.erase j).card+1 := by rw [card_erase_of_mem hj]; have := card_pos.mpr hs; omega
    rw [hc',Nat.factorial_succ,pow_succ,← mul_prod_erase _ (sep k) hj]
    rw [← hc']
    convert h1 using 1
    ring

def overhead (N h : ℕ) : ℝ := 32^(h-1) * Real.exp ((N:ℝ)/16)

theorem overhead_nn (N h : ℕ) : 0 ≤ overhead N h := by unfold overhead; positivity

theorem small_basis (𝕜 : Type*) [RCLike 𝕜] (hk : k ∈ S) (hs : S.card ≤ h)
    (hi : i ≤ N) (hn : ∀ j ∈ S, j ≤ N) :
    ‖eval (i:𝕜) (cardPoly 𝕜 S k)‖ ≤ overhead N h := by
  let E := S.erase k
  let a := E.card
  have ha : a ≤ h-1 := by simp only [a,E,card_erase_of_mem hk]; omega
  have hb : ∏ j ∈ E, sep i j ≤ N^a := by
    refine le_trans (Finset.prod_le_prod (g:=fun _ => N) (fun j hj => ?_)) ?_
    · have := hn j (mem_erase.mp hj).2
      unfold sep
      omega
    simp [a]
  have hc := spaced E k (notMem_erase _ _)
  have he : 0 < ∏ j ∈ E, sep k j := by
    refine Finset.prod_pos fun j hj => ?_
    have := (mem_erase.mp hj).1
    unfold sep
    omega
  have hx : (↑(∏ j ∈ E, sep i j):ℝ) * a.factorial ≤
      (2*(N:ℝ))^a * (↑(∏ j ∈ E, sep k j):ℝ) := by
    norm_cast
    refine (Nat.mul_le_mul hb hc).trans_eq ?_
    rw [mul_pow]
    unfold a
    ring
  rw [magnitude]
  refine le_trans ((div_le_div_iff₀ (by exact_mod_cast he)
    (by exact_mod_cast Nat.factorial_pos a)).mpr hx) ?_
  have h1 := Real.pow_div_factorial_le_exp ((N:ℝ)/16) (by positivity) a
  rw [show (2*(N:ℝ)) = 32 * (N/16:ℝ) by ring,mul_pow,mul_div_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) ha)
    h1 (by positivity) (by positivity)

#print axioms spaced
#print axioms small_basis
end
end GrowthPacking
