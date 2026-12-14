import GrowthCircuitLift
import Mathlib.Data.Nat.Log

/-! Exact uniform phase protocols from arbitrary square formulas. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]

theorem uniform [Nonempty H] (X Y Z : A → Matrix H H ℂ)
    (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (p : ℕ) (hp : 0 < p) (h : 8 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    ∃ (m : Batch A → ℕ) (a : ℝ) (F G K : Quad (Pool m) → Matrix H H ℂ),
      Uniform a F G K ∧ Fintype.card (Quad (Pool m)) ≤ 1024 * Fintype.card A ∧
      (Fintype.card H:ℝ)^3 * (Fintype.card (Quad (Pool m)) * a) ≤
        64 * (8*(p:ℝ))^3 * price X Y Z := by
  let k := Nat.log 2 (Fintype.card H)
  let J := Fin (2^k)
  have hk : Fintype.card J = 2^k := Fintype.card_fin _
  have hlo : Fintype.card J ≤ Fintype.card H := hk.trans_le
    (Nat.pow_log_le_self _ (Fintype.card_pos (α:=H)).ne')
  have hhi : Fintype.card H ≤ 2 * Fintype.card J := by
    rw [hk,mul_comm,← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hlo
  have he : Fintype.card H ≤ Fintype.card (Bool × J) := by simpa using hhi
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  have h' : 8 * Fintype.card A * (Fintype.card J)^2 < 2^p :=
    lt_of_le_of_lt (by gcongr) h
  obtain ⟨m,a,B,C,D,hu,hc,hw⟩ := complex_uniform _ _ _ (crop_exact f X Y Z hid) k hk p hp h'
  obtain ⟨F,G,K,hg⟩ := hu.extend g
  have hr : Fintype.card (Quad (Pool m)) = 8 * Fintype.card (Pool m) := by
    simp only [Quad,Fintype.card_prod,Fintype.card_bool]; ring
  refine ⟨m,a/8,F,G,K,hg,by omega,?_⟩
  have ha := hu.1
  have hh : (Fintype.card H:ℝ) ≤ 2 * Fintype.card J := by exact_mod_cast hhi
  rw [hr,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (2 * Fintype.card J : ℝ)^3 * (8 * Fintype.card (Pool m) * (a/8)) := by gcongr
    _ = 8 * ((Fintype.card J:ℝ)^3 * (Fintype.card (Pool m) * a)) := by ring
    _ ≤ 8 * (8 * (8*(p:ℝ))^3 * price (crop f X) (crop f Y) (crop f Z)) := by gcongr
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_left (crop_price f X Y Z)
        (by positivity : 0 ≤ 64 * (8*(p:ℝ))^3)
      exact le_trans (le_of_eq (by ring)) hh'

/- Recover the tensor identity from all six-index tests. -/
omit [Fintype H] in
theorem uniform_of_game (a : ℝ) (F G K : A → Matrix H H ℂ)
    (ha : 0 < a) (hf : ∀ s i j, ‖F s i j‖ = 1) (hg : ∀ s i j, ‖G s i j‖ = 1)
    (hk : ∀ s i j, ‖K s i j‖ = 1)
    (he : ∀ i j k l m o, (a:ℂ) * ∑ s, F s i m * (G s j o * K s k l) =
      if i = l ∧ j = m ∧ k = o then 1 else 0) : Uniform a F G K := by
  refine ⟨ha,fun _ => ha.le,hf,hg,hk,?_⟩
  ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,
    Matrix.one_apply,Prod.mk.injEq,mul_sum] using he i j k l m o

#print axioms uniform_of_game
#print axioms uniform
end
end GrowthCircuit
