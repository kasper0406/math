import GrowthSliceLaw
import GrowthRecordInfo

/-! Any uniform family of identity resolutions gives a joint law
with conditional rank and filter tests and two global references. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ Ω κ : Type} [Fintype τ] [Fintype Ω] [Fintype κ] [DecidableEq κ]
  (x y : Ω → τ → Matrix κ Unit ℂ) (u v : τ × Ω → ℝ)
  (g : τ → ℝ) (N : ℝ)
local notation "m" => (Fintype.card Ω : ℝ)
local notation "d" => (Fintype.card κ : ℝ)

def Joint (q : τ × Ω → ℝ) : Prop :=
  GrowthRecord.Budget q u v g N ∧
  ∀ i, GrowthSlice.Full (x i) (y i) (fun t => m * q (t,i))

theorem lift (hid : ∀ i, ∑ t, x i t * (y i t)ᵀ = 1)
    (hn : 0 < N) (he : N = d*m)
    (ha : ∀ a, 0 ≤ u a) (hb : ∀ a, 0 ≤ v a)
    (hu : ∀ t, ∑ i, u (t,i) = g t) (hv : ∀ t, ∑ i, v (t,i) = g t)
    (hc : ∀ t i, (‖x i t‖ * ‖y i t‖)^2 = u (t,i) * v (t,i)) :
    ∃ q, Joint x y u v g N q := by
  have hh : 0 < d*m := he ▸ hn
  have hd := pos_of_mul_pos_left hh (Nat.cast_nonneg _)
  have hm := pos_of_mul_pos_right hh (Nat.cast_nonneg _)
  choose p hp using fun i => GrowthSlice.universal _ _ (hid i) hd
  let q (a : τ × Ω) := p a.2 a.1 / m
  have hq (a) : N*q a = d * p a.2 a.1 := by unfold q; rw [he]; field_simp
  have h0 (a) : 0 ≤ q a := div_nonneg (((hp a.2).1.2.1 a.1).1) hm.le
  refine ⟨q,⟨hn,?_,h0,?_,ha,hb,hu,hv,?_⟩,?_⟩
  · rw [Fintype.sum_prod_type,sum_comm]
    have h (i) : ∑ t, q (t,i) = 1/m := by
      simp only [q,← Finset.sum_div,(hp i).1.1]
    simp only [h,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  · intro a
    rw [hq]
    exact GrowthSlice.point _ _ (hp a.2) _
  · rintro ⟨t,i⟩
    rw [hq,← hc]
    exact pow_le_pow_left₀ (mul_nonneg hd.le (((hp i).1.2.1 t).1)) (((hp i).1.2.1 t).2) 2
  · intro i
    rw [show (fun t => m * q (t,i)) = p i from funext fun t => by unfold q; field_simp]
    exact hp i

#print axioms lift
end
end GrowthConditional
