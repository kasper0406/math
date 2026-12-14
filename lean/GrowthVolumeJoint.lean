import GrowthVolumeScore
import GrowthFusionPacked

/-! Weighted volume inequality from any common log-cost witness. -/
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

include hp in
theorem inequality (hn : 0 < n) (x y z : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    (hs : ∀ t, 0 < p t → 0 < x t ∧ 0 < y t ∧ 0 < z t)
    (ha : 0 < vol A x) (hb : 0 < vol B y) (hc : 0 < vol C z) :
    entropy p + price x p + price y p + price z p + 2 * (b-3*log n) ≤
      score A x + score B y + score C z := by
  obtain ⟨L,hL,h₁⟩ := leg A x hn hx ha p hp.1 hp.2.1 (fun t h => (hs t h).1)
  obtain ⟨P,hP,h₂⟩ := leg B y hn hy hb p hp.1 hp.2.1 (fun t h => (hs t h).2.1)
  obtain ⟨Q,hQ,h₃⟩ := leg C z hn hz hc p hp.1 hp.2.1 (fun t h => (hs t h).2.2)
  obtain ⟨hs',hl⟩ := hp.2.2 L P Q hL hP hQ
  have ht (t : τ) (h : 0 < p t) :
      0 < length A L t ∧ 0 < length B P t ∧ 0 < length C Q t := by
    have hg : 0 < length A L t * length B P t * length C Q t := hs' t h
    have hj := pos_of_mul_pos_left hg (by unfold length; positivity)
    exact ⟨pos_of_mul_pos_left hj (by unfold length; positivity),
      pos_of_mul_pos_right hj (by unfold length; positivity),
      pos_of_mul_pos_right hg (by unfold length; positivity)⟩
  have hh (t : τ) : p t * log (cost A B C L P Q t) =
      p t * log (length A L t) + p t * log (length B P t) + p t * log (length C Q t) := by
    rcases (hp.2.1 t).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨h₄,h₅,h₆⟩ := ht t h
    change p t * log (length A L t * length B P t * length C Q t) = _
    rw [log_mul (mul_pos h₄ h₅).ne' h₆.ne',log_mul h₄.ne' h₅.ne']
    ring
  simp only [hh,sum_add_distrib] at hl
  linarith only [hl,h₁ (fun t h => (ht t h).1),h₂ (fun t h => (ht t h).2.1),
    h₃ (fun t h => (ht t h).2.2)]

#print axioms inequality

end
end GrowthVolumeLaw
