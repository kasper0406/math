import GrowthRepair
import GrowthDualExact

/-! Optimizing a linear combination of product count and growth preserves
a hypothetical small-growth regime while ruling out concentrated weights. -/
namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [Fintype σ]
local notation "M" => Matrix ι ι 𝕜
local notation "V" => Matrix Unit ι 𝕜

def price (b : ℝ) (A B C : τ → M) :=
  (∑ t, weights A B C t) + b * Fintype.card τ

def prices (ι : Type) [Fintype ι] [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜] (b : ℝ) : Set ℝ :=
  {z | ∃ (T : Type) (_ : Fintype T) (A B C : T → Matrix ι ι 𝕜),
    (∑ t, term (A t) (B t) (C t) = 1) ∧ price b A B C = z}

def Efficient (b ε : ℝ) (A B C : τ → M) :=
  (∑ t, term (A t) (B t) (C t) = 1) ∧
  ∀ z ∈ prices ι 𝕜 b, price b A B C ≤ z + ε

variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

/-- No assumed minimizer or bound on the number of auxiliary terms. -/
theorem efficient_exists (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ (T : Type) (_ : Fintype T) (D F H : T → M),
      Efficient b ε D F H ∧ price b D F H ≤ price b A B C := by
  let S := prices ι 𝕜 b
  have ha : price b A B C ∈ S := ⟨τ,inferInstance,A,B,C,hid,rfl⟩
  have hu : BddBelow S := by
    refine ⟨0,?_⟩
    rintro z ⟨T,_,D,F,H,_,rfl⟩
    exact add_nonneg (sum_nonneg (fun i _ => weights_nonneg _ _ _ i))
      (mul_nonneg hb (Nat.cast_nonneg _))
  by_cases hx : price b A B C ≤ sInf S + ε
  · exact ⟨τ,inferInstance,A,B,C,⟨hid,fun z hz =>
      hx.trans (add_le_add_left (csInf_le hu hz) _)⟩,le_rfl⟩
  obtain ⟨_,⟨T,hT,D,F,H,hh,rfl⟩,hc⟩ := exists_lt_of_csInf_lt (s := S) ⟨_,ha⟩
    (lt_add_of_pos_right (sInf S) he)
  exact ⟨T,hT,D,F,H,⟨hh,fun z hz =>
    hc.le.trans (add_le_add_left (csInf_le hu hz) _)⟩,hc.le.trans (le_of_not_ge hx)⟩

theorem rotate (h : Efficient b ε A B C) : Efficient b ε B C A := by
  have ht := GrowthFrame.cycleId A B C (fun _ => 1) (by simpa using h.1)
  have he : price b B C A = price b A B C := by
    unfold price
    congr 1
    exact sum_congr rfl fun t _ => by unfold weights growth; ring
  exact ⟨by simpa using ht,fun z hz => he.le.trans (h.2 z hz)⟩

/-- Uniform in the tested direction, including directions selected
after inspecting the efficient formula. -/
theorem directional (h : Efficient b ε A B C) (D : M) (hd : ‖D‖ = 1)
    (u w : σ → V) (hu : ∀ i j : ι, star (D i j) = ∑ a : σ, u a () i * w a () j) :
    (∑ t, weights A B C t * ‖dotF D (unitFactor (A t))‖^2) ≤
      2 * ((Fintype.card ι : ℝ) * ((∑ a, ‖u a‖*‖w a‖) + b*Fintype.card σ) + ε) := by
  let X : τ ⊕ (σ × ι) → M := Sum.elim (fun t => cut D (A t)) (fun _ => D)
  let Y : τ ⊕ (σ × ι) → M := Sum.elim B (fun t => rightRow (w t.1) t.2)
  let Z : τ ⊕ (σ × ι) → M := Sum.elim C (fun t => leftRow (u t.1) t.2)
  have hid : ∑ t, term (X t) (Y t) (Z t) = 1 := by
    rw [Fintype.sum_sum_type]
    exact exact_repair A B C D u w h.1 hu
  have hp := h.2 _ ⟨_,inferInstance,X,Y,Z,hid,rfl⟩
  simp only [price,weights,X,Y,Z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,cost_repair D u w hd] at hp
  have he := sum_le_sum (s := univ) (fun t _ => cut_save D (A t) (B t) (C t) hd)
  rw [← mul_sum, sum_sub_distrib] at he
  unfold weights
  linarith only [he,hp]

/-- Finitely many unit outer products imply an individual weight cap.
No sparsity hypothesis is imposed on the rest of the formula. -/
theorem weight_cap (h : Efficient b ε A B C) (j : τ) (hj : A j ≠ 0)
    (u w : σ → V) (hu : ∀ i k : ι, star (unitFactor (A j) i k) =
      ∑ a : σ, u a () i * w a () k) :
    weights A B C j ≤
      2 * ((Fintype.card ι : ℝ) * ((∑ a, ‖u a‖*‖w a‖) + b*Fintype.card σ) + ε) := by
  let D := unitFactor (A j)
  have hd : ‖D‖ = 1 := unit_norm _ hj
  have he : dotF D D = 1 := by rw [dotF,square_trace,hd]; simp
  have hh := (single_le_sum (f := fun t => weights A B C t * ‖dotF D (unitFactor (A t))‖^2)
      (fun t _ => mul_nonneg (weights_nonneg _ _ _ _) (sq_nonneg _)) (mem_univ j)).trans
        (directional A B C h D hd u w hu)
  change weights A B C j * ‖dotF D D‖^2 ≤ _ at hh
  simpa only [he,norm_one,one_pow,mul_one] using hh

end
end GrowthRepair
