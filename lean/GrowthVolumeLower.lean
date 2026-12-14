import GrowthVolumeEntropy

/-! No optimization over a hidden law remains in these determinant tests. -/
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

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)

include hid in
theorem exact_witness (hn : 0 < n) :
    ∃ p, Witness A B C p (3*log n) := by
  obtain ⟨p,hp⟩ := GrowthFilter.universal A B C hid hn
  refine ⟨p,?_⟩
  have he : log (n^3) = 3*log n := by rw [Real.log_pow]; norm_num
  rw [← he]
  exact hp

include hid in
theorem lower (hn : 0 < n) (x y z : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    {k : ℝ} (hk : 0 < k)
    (hd : ∀ t, 0 < g t → k * g t ≤ x t * y t * z t) :
    0 < vol A x ∧ 0 < vol B y ∧ 0 < vol C z ∧
      3 * log n + log k ≤ score A x + score B y + score C z := by
  obtain ⟨q,hq⟩ := exact_witness A B C hid hn
  obtain ⟨hu,hl⟩ := hq.2.2 1 1 1 (by simp) (by simp) (by simp)
  simp only [GrowthFilter.original] at hu hl
  have hp' (t : τ) (h : 0 < q t) : 0 < x t ∧ 0 < y t ∧ 0 < z t := by
    have hh := (mul_pos hk (hu t h)).trans_le (hd t (hu t h))
    have h' := pos_of_mul_pos_left hh (hz t)
    exact ⟨pos_of_mul_pos_left h' (hy t),pos_of_mul_pos_right h' (hx t),
      pos_of_mul_pos_right hh (mul_nonneg (hx t) (hy t))⟩
  obtain ⟨ha,hb,hc',hv⟩ := volumes A B C hq hn x y z hx hy hz hp'
  refine ⟨ha,hb,hc',le_trans ?_ hv⟩
  have ht (t : τ) : q t * log (g t) + q t * log k ≤
      q t * log (x t) + q t * log (y t) + q t * log (z t) := by
    rcases (hq.2.1 t).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨a₁,a₂,a₃⟩ := hp' t h
    have hg := hu t h
    have hh := Real.log_le_log (mul_pos hk hg) (hd t hg)
    rw [log_mul hk.ne' hg.ne',log_mul (mul_pos a₁ a₂).ne' a₃.ne',log_mul a₁.ne' a₂.ne'] at hh
    simpa only [mul_add,add_comm (q t * log k)] using mul_le_mul_of_nonneg_left hh h.le
  have hh := sum_le_sum (s:=univ) (fun t _ => ht t)
  simp only [sum_add_distrib,← sum_mul,hq.1,one_mul] at hh
  unfold price
  linarith only [hl,hh]

#print axioms exact_witness
#print axioms lower

end
end GrowthVolumeLaw
