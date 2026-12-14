import GrowthLensDelete

/-! A lower bound for the graph of significant correlations after
deleting arbitrary labels from both sides. -/
namespace GrowthLens
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)

variable [DecidableEq τ] [DecidableEq σ]
  (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))

omit [DecidableEq τ] [DecidableEq σ] [Fintype τ] [Fintype σ] [DecidableEq ι] in
def corr (t : τ) (s : σ) :=
  ‖∑ z : ι × ι, unitFactor (A t) z.1 z.2 * star (unitFactor (E s) z.1 z.2)‖

omit [DecidableEq τ] [DecidableEq σ] [Fintype τ] [Fintype σ] in
theorem entry (t : τ) (s : σ) :
    ‖(rows A g * (rows E h)ᴴ) t s‖ = g t * h s * corr A E t s := by
  have ht : 0 ≤ g t := by unfold growth; positivity
  have hs : 0 ≤ h s := by unfold growth; positivity
  rw [Matrix.mul_apply,show g t * h s = ‖((g t:ℝ):𝕜) * ((h s:ℝ):𝕜)‖ from by
    rw [norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg ht,abs_of_nonneg hs]]
  unfold corr
  rw [← norm_mul,mul_sum]
  apply congrArg norm
  refine sum_congr rfl fun z _ => ?_
  simp only [rows,Matrix.of_apply,conjTranspose_apply,RCLike.star_def,map_mul,RCLike.conj_ofReal]
  ring

variable (ha : ∑ t, term (A t) (B t) (C t) = 1) (he : ∑ s, term (E s) (F s) (G s) = 1)
include ha he

theorem graph (J : Finset τ) (K : Finset σ) :
    max (n^2 - J.card) 0 * max (n^2 - K.card) 0 ≤
      ∑ t ∈ Jᶜ, ∑ s ∈ Kᶜ, min 1 (g t * h s * corr A E t s) := by
  have hw : Y * rows A g = T := exact_frame A B C (fun _ => 1) g ha (fun _ => one_mul _)
  have hv : Z * rows E h = T := exact_frame E F G (fun _ => 1) h he (fun _ => one_mul _)
  have hh : Y * (rows A g * (rows E h)ᴴ) * Zᴴ = T*Tᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hw,hv]
  simpa only [entry] using deletion B C F G _ hh J K

theorem tail (J : Finset τ) (K : Finset σ) (ε : ℝ) :
    max (n^2 - J.card) 0 * max (n^2 - K.card) 0 ≤
      (((Jᶜ ×ˢ Kᶜ).filter (fun p => ε < corr A E p.1 p.2)).card : ℝ) +
      (∑ t ∈ Jᶜ, g t) * (∑ s ∈ Kᶜ, h s) * max ε 0 := by
  let S := Jᶜ ×ˢ Kᶜ
  have hh (t s) : min 1 (g t * h s * corr A E t s) ≤
      (if ε < corr A E t s then 1 else 0) + g t * h s * max ε 0 := by
    have hg : 0 ≤ g t * h s := by unfold growth; positivity
    split
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hg (le_max_right _ _)))
    · next hu =>
      rw [zero_add]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        ((le_of_not_gt hu).trans (le_max_left _ _)) hg)
  apply (graph B C F G A E ha he J K).trans
  have hc : (((S.filter (fun p => ε < corr A E p.1 p.2)).card : ℝ)) =
      ∑ t ∈ Jᶜ, ∑ s ∈ Kᶜ, if ε < corr A E t s then (1:ℝ) else 0 := by
    have hx : (∑ p ∈ S, if ε < corr A E p.1 p.2 then (1:ℝ) else 0) =
        (((S.filter (fun p => ε < corr A E p.1 p.2)).card : ℝ)) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [← hx,sum_product]
  have hu := sum_le_sum (s:=Jᶜ) fun t _ => sum_le_sum (s:=Kᶜ) fun s _ => hh t s
  rw [hc]
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at hu
  exact hu

#print axioms graph
#print axioms tail
end
end GrowthLens
