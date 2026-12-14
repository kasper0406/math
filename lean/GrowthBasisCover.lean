import GrowthBasisRotate

/-! Several pairs of diagonalizing bases may use different conditional
laws. The total deficit from each law pays once. -/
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

variable {δ : Type} [Fintype δ]

theorem grouped (V W : δ → unitaryGroup ι ℂ) (q : δ → τ × ι × ι → ℝ)
    (h : ∀ j, AtBasis A B C (V j) (W j) (q j)) (b : τ → δ)
    (hd : ∀ t, Sparse ((V (b t)).valᴴ * C t * (W (b t)).val)) :
    let x := fun t => N * mass (q (b t)) t
    G - Fintype.card δ * (G - N) ≤ ∑ t, x t ∧ (∑ t, x t)^3 ≤ G^2 * R := by
  intro x
  have hc := fun j => caps A B C (h j)
  refine ⟨?_,aggregate x _ (fun t => (hc (b t)).2.1 t)
    (fun t => by unfold growth; positivity) (fun t => (hc (b t)).2.2.2 t (hd t))⟩
  let f (t : τ) (j : δ) := g t - N * mass (q j) t
  have hf (t j) : 0 ≤ f t j := sub_nonneg.mpr ((hc j).2.2.1 t)
  have he (j) : ∑ t, f t j = G - N := by
    simp only [f,sum_sub_distrib,(hc j).1]
  have hs : ∑ t, (g t - x t) ≤ ∑ t, ∑ j, f t j :=
    sum_le_sum fun t _ => single_le_sum (f:=f t) (fun _ _ => hf _ _) (mem_univ (b t))
  rw [sum_sub_distrib,sum_comm] at hs
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hs
  linarith only [hs]

theorem cover (h : AllTests A B C) (V W : δ → unitaryGroup ι ℂ) (b : τ → δ)
    (hd : ∀ t, Sparse ((V (b t)).valᴴ * C t * (W (b t)).val)) :
    (G - Fintype.card δ * (G - N))^3 ≤ G^2 * R := by
  choose q hq using fun j => h (V j) (W j)
  obtain ⟨hl,hu⟩ := grouped A B C V W q hq b hd
  exact (Odd.strictMono_pow (n:=3) (by decide)).monotone hl |>.trans hu

theorem all_bases (h : AllTests A B C) :
    (G - R * (G - N))^3 ≤ G^2 * R := by
  choose V W hw using fun t => svd (C t)
  exact cover A B C h V W id hw

theorem rigidity (h : AllTests A B C) (hg : G = N) :
    Fintype.card ι ^ 3 ≤ Fintype.card τ := by
  have hh := all_bases A B C h
  rw [hg,sub_self,mul_zero,sub_zero] at hh
  have hn := (h 1 1).choose_spec
  unfold AtBasis at hn
  have hp := hn.positive
  have hle : N ≤ R := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [hh]
  exact_mod_cast hle

#print axioms grouped
#print axioms cover
#print axioms all_bases
#print axioms rigidity
end
end GrowthBasis
