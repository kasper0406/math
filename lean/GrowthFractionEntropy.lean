import GrowthFractionFrame

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

open Real

def entropy (p : τ → ℝ) := -∑ i, p i * log (p i)

omit [DecidableEq τ] in
theorem lower {p c : τ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∑ i, p i = 1)
    (h : ∀ i, 0 ≤ p i ∧ a*p i ≤ c i) :
    log a ≤ entropy p + ∑ i, p i * log (c i) := by
  have hh (i : τ) : p i * log a + p i * log (p i) ≤ p i * log (c i) := by
    rcases (h i).1.eq_or_lt with he|he
    · simp [← he]
    rw [← mul_add,← log_mul ha.ne' he.ne']
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (h i).2) he.le
  have hl := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,← sum_mul,hp,one_mul] at hl
  unfold entropy
  linarith

omit [DecidableEq τ] in
theorem upper {p g : τ → ℝ} (hp : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, 0 < p i → 0 < g i) :
    entropy p + ∑ i, p i * log (g i) ≤ log (∑ i, g i) := by
  let G := ∑ i, g i
  have hG : 0 < G := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
      by_contra! h
      linarith [sum_nonpos (s:=univ) (fun i _ => h i)]
    exact sum_pos' (fun i _ => hg i) ⟨i,mem_univ _,hs i hi⟩
  have hh (i : τ) : p i * log (g i) - p i * log (p i) - p i * log G ≤ g i/G - p i := by
    rcases (hn i).eq_or_lt with he|he
    · simpa only [← he,zero_mul,sub_zero] using div_nonneg (hg i) hG.le
    have hu := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hs i he) (mul_pos he hG))) he.le
    rw [log_div (hs i he).ne' (by positivity),log_mul he.ne' hG.ne',
      mul_sub (p i) (g i / (p i*G)),show p i*(g i/(p i*G)) = g i / G by field_simp] at hu
    linarith
  have hu := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_sub_distrib,← sum_mul,← sum_div,hp,one_mul] at hu
  rw [div_self hG.ne'] at hu
  unfold entropy
  unfold G at hu
  linarith

omit [DecidableEq τ] in
theorem logs {p g c : τ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∑ i, p i = 1)
    (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, 0 ≤ p i ∧ a*p i ≤ min 1 (g i*c i)) :
    log a ≤ entropy p ∧ log a ≤ entropy p + ∑ i, p i * log (g i*c i) ∧
    log a - log (∑ i,g i) ≤ ∑ i, p i * log (c i) := by
  have hn := lower (p:=p) (c:=fun _ => 1) ha hp fun i =>
    ⟨(h i).1,(h i).2.trans (min_le_left _ _)⟩
  have hw (i) := (h i).2.trans (min_le_right _ _)
  have he := lower (p:=p) (c:=fun i => g i*c i) ha hp fun i => ⟨(h i).1,hw i⟩
  refine ⟨by simpa using hn,he,?_⟩
  have hpos (i) (hi : 0 < p i) : 0 < g i ∧ 0 < c i :=
    (mul_pos_iff.mp ((mul_pos ha hi).trans_le (hw i))).resolve_right fun h => (hg i).not_gt h.1
  have hu := upper hp (fun i => (h i).1) hg (fun i hi => (hpos i hi).1)
  have ht (i) : p i * log (g i*c i) = p i * log (g i) + p i * log (c i) := by
    rcases (h i).1.eq_or_lt with hi|hi
    · simp [← hi]
    rw [log_mul (hpos i hi).1.ne' (hpos i hi).2.ne',mul_add]
  simp only [ht,sum_add_distrib] at he
  linarith

#print axioms logs

end
end GrowthFraction
