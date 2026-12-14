import GrowthFilterFamily
import GrowthFractionEntropy

/-! A bound shared across incompatible choices of orthonormal bases.
The weights used to combine the tests are unrelated to the label law. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact GrowthJoint.Fejer Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N : Matrix (ι × ι) (ι × ι) ℂ)
  (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)

local notation "g" => (fun t => growth (A t) (B t) (C t))
variable {p : τ → ℝ} (hp : Law A B C p)

omit [Fintype τ] in
theorem original (t : τ) : cost A B C 1 1 1 t = g t := by
  simp only [cost,col_norm,one_mulVec,flat,Fintype.sum_prod_type,growth,
    ← GrowthAlignment.rowSquare,Real.sqrt_sq (norm_nonneg _)]

def Test (f : τ → ℝ) : Prop :=
  ∃ L M N : U, ‖L.det‖ = 1 ∧ ‖M.det‖ = 1 ∧ ‖N.det‖ = 1 ∧
    ∀ t, cost A B C L M N t ≤ g t * exp (-f t)

include hp in
theorem penalty {f : τ → ℝ} (hf : Test A B C f) :
    log (n^3) + ∑ t, p t * f t ≤ GrowthFraction.entropy p + ∑ t, p t * log (g t) := by
  obtain ⟨X,Y,Z,hX,hY,hZ,h⟩ := hf
  obtain ⟨hs,hm⟩ := hp.2.2 X Y Z hX hY hZ
  rw [← le_sub_iff_add_le,add_sub_assoc,← sum_sub_distrib]
  refine hm.trans (add_le_add le_rfl (sum_le_sum (fun t _ => ?_)))
  rcases (hp.2.1 t).eq_or_lt with h0|h0
  · rw [← h0]; simp
  have hc := (hs t h0).trans_le (h t)
  have hg := (pos_of_mul_pos_left hc (exp_pos _).le)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ h0.le
  simpa only [Real.log_mul hg.ne' (exp_pos _).ne',Real.log_exp,sub_eq_add_neg] using
    log_le_log (hs t h0) (h t)

include hp in
theorem excess {f : τ → ℝ} (hf : Test A B C f) :
    log (n^3) + ∑ t, p t * f t ≤ log (∑ t, g t) := by
  have ho := (hp.2.2 1 1 1 (by simp) (by simp) (by simp)).1
  simp only [original] at ho
  exact (penalty A B C hp hf).trans
    (GrowthFraction.upper hp.1 hp.2.1 (fun t => by unfold growth; positivity) ho)

include hid in
theorem cover (hn : 0 < n) {σ : Type} [Fintype σ]
    (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hu : ∑ s, w s = 1)
    (f : σ → τ → ℝ) (hf : ∀ s, Test A B C (f s))
    (d : ℝ) (hd : ∀ t, 0 < g t → d ≤ ∑ s, w s * f s t) :
    n^3 * exp d ≤ ∑ t, g t := by
  obtain ⟨q,hq⟩ := universal A B C hid hn
  have ho := (hq.2.2 1 1 1 (by simp) (by simp) (by simp)).1
  simp only [original] at ho
  have hh : d ≤ ∑ t, q t * ∑ s, w s * f s t := by
    calc
      d = ∑ t, q t * d := by rw [← sum_mul,hq.1,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        rcases (hq.2.1 t).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (hd t (ho t h)) h.le
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  have hl := sum_le_sum (s:=univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (excess A B C hq (hf s)) (hw s))
  simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul,mul_sum] at hl
  simp_rw [mul_left_comm (q _) (w _)] at hh
  have hg : 0 < ∑ t, g t := by
    have he := lower A B C 1 1 1 (by simp) (by simp) (by simp) hid
    simp only [original] at he
    exact (by positivity : 0 < n^3).trans_le he
  rw [← Real.exp_log hg,← Real.exp_log (by positivity : 0 < n^3),← Real.exp_add]
  exact exp_le_exp.mpr ((add_le_add le_rfl hh).trans hl)

#print axioms penalty
#print axioms excess
#print axioms cover

end
end GrowthFilter
