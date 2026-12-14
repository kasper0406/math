import GrowthVolumeSupport

/-! A common budget for the divergence from growth weights and the
three anisotropy deficits of the normalized coefficient matrices. -/
namespace GrowthVolumeLaw
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (A : τ → Matrix ι ι ℂ) (w : τ → ℝ)

open GrowthFusion.Filter
variable (B C : τ → Matrix ι ι ℂ) {p : τ → ℝ} {b : ℝ}
  (hp : Witness A B C p b)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def divergence (p u : τ → ℝ) : ℝ := log (∑ i, u i) - (entropy p + price u p)

theorem charges (hq : ∀ t, 0 ≤ p t) (hs : ∀ t, 0 < p t → 0 < ‖A t‖) :
    price (inverse A p) p = -entropy p - 2*price (fun t => ‖A t‖) p := by
  unfold GrowthFraction.entropy price
  rw [neg_neg,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases (hq t).eq_or_lt with h|h
  · simp [← h]
  rw [inverse,log_div h.ne' (pow_pos (hs t h) 2).ne',log_pow,Nat.cast_ofNat]
  ring

include hp in
theorem response (hn : 0 < n) :
    0 ≤ divergence p g ∧ 0 ≤ loss A p ∧ 0 ≤ loss B p ∧ 0 ≤ loss C p ∧
    divergence p g + (loss A p + loss B p + loss C p)/2 ≤ log (∑ t, g t) - b := by
  have hh := sizes A B C hp
  have ht (t : τ) (h : 0 < p t) : 0 < g t := by
    obtain ⟨ha,hb,hc⟩ := hh t h
    exact mul_pos (mul_pos ha hb) hc
  have hd : 0 ≤ divergence p g := sub_nonneg.mpr (GrowthFraction.upper hp.1 hp.2.1
    (fun t => show 0 ≤ g t from by unfold growth; positivity) ht)
  have he (t : τ) (h : 0 < p t) : 0 < inverse A p t ∧ 0 < inverse B p t ∧
      0 < inverse C p t := by
    obtain ⟨ha,hb,hc⟩ := hh t h
    exact ⟨div_pos h (pow_pos ha _),div_pos h (pow_pos hb _),div_pos h (pow_pos hc _)⟩
  obtain ⟨h₁,h₂,h₃,hv⟩ := volumes A B C hp hn (inverse A p) (inverse B p) (inverse C p)
    (fun t => div_nonneg (hp.2.1 t) (sq_nonneg _))
    (fun t => div_nonneg (hp.2.1 t) (sq_nonneg _))
    (fun t => div_nonneg (hp.2.1 t) (sq_nonneg _)) he
  have ha (t) (h : 0 < p t) := (hh t h).1
  have hb (t) (h : 0 < p t) := (hh t h).2.1
  have hc (t) (h : 0 < p t) := (hh t h).2.2
  refine ⟨hd,nonnegative A hn hp.1 hp.2.1 ha h₁,nonnegative B hn hp.1 hp.2.1 hb h₂,
    nonnegative C hn hp.1 hp.2.1 hc h₃,?_⟩
  have hg : price g p =
      price (fun t => ‖A t‖) p + price (fun t => ‖B t‖) p + price (fun t => ‖C t‖) p := by
    unfold price
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rcases (hp.2.1 t).eq_or_lt with h|h
    · simp [← h]
    simp only [growth,log_mul (mul_pos (ha t h) (hb t h)).ne' (hc t h).ne',
      log_mul (ha t h).ne' (hb t h).ne',mul_add]
  rw [charges A hp.2.1 ha,charges B hp.2.1 hb,charges C hp.2.1 hc] at hv
  rw [divergence,hg]
  unfold loss
  linarith only [hv]

#print axioms response

end
end GrowthVolumeLaw
