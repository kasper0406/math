import GrowthBasisMany

/-! Any family of sparse approximants to the output factors incurs
a residual cost, even when the supports are unrelated. -/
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

variable (S : τ → Finset (ι × ι)) (D : τ → Matrix ι ι ℂ)

omit [Fintype τ] in
theorem tail_approx (t : τ) (hs : ∀ i k, (i,k) ∉ S t → D t k i = 0) :
    tail C t (S t) ≤ ‖C t - D t‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [tail,sq_sqrt (by positivity)]
  have he : ∑ u ∈ (S t)ᶜ, ‖C t u.2 u.1‖^2 =
      ∑ u ∈ (S t)ᶜ, ‖(C t - D t) u.2 u.1‖^2 := by
    refine sum_congr rfl fun u hu => ?_
    rw [Matrix.sub_apply,hs u.1 u.2 (mem_compl.mp hu),sub_zero]
  rw [he]
  refine le_trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) ?_
  rw [Fintype.sum_prod_type,GrowthAlignment.rowSquare,sum_comm]

def residual := ∑ t, growth (A t) (B t) (C t - D t)

variable (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < (Fintype.card ι : ℝ))
  (hs : ∀ t i k, (i,k) ∉ S t → D t k i = 0)
  (d e : τ → ℝ) (hd : ∀ t, 0 ≤ d t) (he : ∀ t, 0 ≤ e t)
  (hr : ∀ t, Degree (S t) Prod.fst (d t)) (hc : ∀ t, Degree (S t) Prod.snd (e t))

include hid hn hs hd he hr hc

theorem approx_degree :
    (N - residual A B C D)^3 ≤ G^2 * ∑ t, d t * e t := by
  refine le_trans ?_ (exact_degree A B C S hid hn d e hd he hr hc)
  apply (Odd.strictMono_pow (n:=3) (by decide)).monotone
  apply sub_le_sub le_rfl
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (tail_approx C S D t (hs t)) (by positivity)

theorem normalized (K η : ℝ) (hg : G ≤ K * N) (herr : residual A B C D ≤ η * N) :
    (1 - η)^3 * N ≤ K^2 * ∑ t, d t * e t := by
  have ht := approx_degree A B C S D hid hn hs d e hd he hr hc
  have h1 := (Odd.strictMono_pow (n:=3) (by decide)).monotone (sub_le_sub (le_refl N) herr)
  have h2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => by unfold growth; positivity)) hg 2
  have h3 := mul_le_mul_of_nonneg_right h2 (sum_nonneg (s:=univ) fun t _ =>
    mul_nonneg (hd t) (he t))
  have hp : 0 < N := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [h1.trans (ht.trans h3)]

#print axioms tail_approx
#print axioms approx_degree
#print axioms normalized
end
end GrowthBasis
