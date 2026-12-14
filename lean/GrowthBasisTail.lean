import GrowthBasisDegree

/-! Any fixed choice of masks leaves a quantitative Frobenius tail
when its total weighted size is small. -/
namespace GrowthBasis
open Matrix GrowthExact GrowthConditional GrowthRecord Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ
local notation "U" => unitaryGroup ι ℂ
local notation "N" => (Fintype.card ι : ℝ)^3
local notation "R" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "G" => (∑ t, g t)

variable (S : τ → Finset (ι × ι))
def lost := ∑ t, outside A B C t (S t)
def sizeSq := ∑ t, capacity A B t (S t) ^ 2

theorem single_mask {q : τ × ι × ι → ℝ} (h : Test A B C q) (t : τ) :
    max 0 (N * mass q t - outside A B C t (S t)) ^ 3 ≤
      (g t)^2 * capacity A B t (S t) ^ 2 := by
  refine le_trans ?_ (on_mask A B C h t (S t))
  apply (Odd.strictMono_pow (n:=3) (by decide)).monotone
  apply max_le (sum_nonneg fun _ _ => mul_nonneg h.positive.le (h.nonnegative _))
  rw [mass,Finset.mul_sum,← sum_add_sum_compl (S t)]
  linarith only [off_mask A B C h t (S t)]

theorem mask_sum (x : τ → ℝ) (h : ∀ t,
    max 0 (x t - outside A B C t (S t)) ^ 3 ≤ (g t)^2 * capacity A B t (S t) ^ 2) :
    ((∑ t, x t) - lost A B C S)^3 ≤ G^2 * sizeSq A B S := by
  have hh := weighted (fun t => max 0 (x t - outside A B C t (S t))) _
    (fun t => capacity A B t (S t)) (fun _ => le_max_left _ _)
    (fun _ => by unfold growth; positivity)
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) h
  refine le_trans ?_ hh
  apply (Odd.strictMono_pow (n:=3) (by decide)).monotone
  rw [lost,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right _ _

theorem mask_bound {q : τ × ι × ι → ℝ} (h : Test A B C q) :
    (N - lost A B C S)^3 ≤ G^2 * sizeSq A B S := by
  have he := mask_sum A B C S (fun t => N * mass q t) (single_mask A B C S h)
  rwa [← Finset.mul_sum,GrowthRecord.total q h.total,mul_one] at he

theorem exact_mask (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    (N - lost A B C S)^3 ≤ G^2 * sizeSq A B S := by
  obtain ⟨q,hq⟩ := GrowthConditional.pair A B C hid hn
  exact mask_bound A B C S hq.1

theorem exact_degree (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < (Fintype.card ι : ℝ))
    (d e : τ → ℝ) (hd : ∀ t, 0 ≤ d t) (he : ∀ t, 0 ≤ e t)
    (hr : ∀ t, Degree (S t) Prod.fst (d t)) (hc : ∀ t, Degree (S t) Prod.snd (e t)) :
    (N - lost A B C S)^3 ≤ G^2 * ∑ t, d t * e t :=
  (exact_mask A B C S hid hn).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => capacity_degree A B t (S t) _ _ (hd t) (he t) (hr t) (hc t))
    (sq_nonneg _))

#print axioms single_mask
#print axioms mask_sum
#print axioms mask_bound
#print axioms exact_mask
#print axioms exact_degree
end
end GrowthBasis
