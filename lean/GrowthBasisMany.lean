import GrowthBasisTail

/-! The masks can differ for every label, with a choice among a
finite family of outer bases. -/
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

variable {δ : Type} [Fintype δ] (V W : δ → unitaryGroup ι ℂ)
  (b : τ → δ) (S : τ → Finset (ι × ι))

def lrot (t : τ) := (W (b t)).valᴴ * A t
def rrot (t : τ) := B t * (V (b t)).val
def outrot (t : τ) := (V (b t)).valᴴ * C t * (W (b t)).val

local notation "X" => (lrot A W b)
local notation "Y" => (rrot B V b)
local notation "Z" => (outrot C V W b)

theorem masks (q : δ → τ × ι × ι → ℝ)
    (h : ∀ j, AtBasis A B C (V j) (W j) (q j)) :
    let x := fun t => N * mass (q (b t)) t
    G - Fintype.card δ * (G - N) ≤ ∑ t, x t ∧
    ((∑ t, x t) - lost X Y Z S)^3 ≤ G^2 * sizeSq X Y S := by
  intro x
  have hc := fun j => caps A B C (h j)
  have he (t : τ) : growth (X t) (Y t) (Z t) = g t :=
    rotated_growth A B C (V (b t)) (W (b t)) t
  constructor
  · let f (t : τ) (j : δ) := g t - N * mass (q j) t
    have hf (t j) : 0 ≤ f t j := sub_nonneg.mpr ((hc j).2.2.1 t)
    have ht (j) : ∑ t, f t j = G - N := by
      simp only [f,sum_sub_distrib,(hc j).1]
    have hs : ∑ t, (g t - x t) ≤ ∑ t, ∑ j, f t j :=
      sum_le_sum fun t _ => single_le_sum (f:=f t) (fun _ _ => hf _ _) (mem_univ (b t))
    rw [sum_sub_distrib,sum_comm] at hs
    simp only [ht,sum_const,card_univ,nsmul_eq_mul] at hs
    linarith only [hs]
  have hm := mask_sum X Y Z S x (fun t => single_mask _ _ _ S (h (b t)) t)
  simpa only [he] using hm

theorem many (h : AllTests A B C) :
    (G - Fintype.card δ * (G - N) - lost X Y Z S)^3 ≤ G^2 * sizeSq X Y S := by
  choose q hq using fun j => h (V j) (W j)
  obtain ⟨hl,hu⟩ := masks A B C V W b S q hq
  exact ((Odd.strictMono_pow (n:=3) (by decide)).monotone
    (sub_le_sub hl le_rfl)).trans hu

theorem many_degree (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < (Fintype.card ι : ℝ))
    (d e : τ → ℝ) (hd : ∀ t, 0 ≤ d t) (he : ∀ t, 0 ≤ e t)
    (hr : ∀ t, Degree (S t) Prod.fst (d t)) (hc : ∀ t, Degree (S t) Prod.snd (e t)) :
    (G - Fintype.card δ * (G - N) - lost X Y Z S)^3 ≤ G^2 * ∑ t, d t * e t :=
  (many A B C V W b S (exact_tests A B C hid hn)).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => capacity_degree X Y t (S t) _ _ (hd t) (he t) (hr t) (hc t))
    (sq_nonneg _))

#print axioms masks
#print axioms many
#print axioms many_degree
end
end GrowthBasis
