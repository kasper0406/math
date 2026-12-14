import GrowthFusionPacked

/-! Geometric consequences of a label law valid for all filters. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section

open Matrix GrowthTriple GrowthFilter GrowthExact
open scoped Matrix.Norms.Frobenius
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N X Y Z : Matrix (ι × ι) (ι × ι) ℂ) (a b c : (ι × ι) → ℝ)
  (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))


variable {p : τ → ℝ} {β : ℝ} (hp : Witness A B C p β)

include hp in
theorem deduct {f : τ → ℝ} (hf : Test A B C f) :
    β + ∑ t, p t * f t ≤ GrowthFraction.entropy p + ∑ t, p t * log (g t) := by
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
theorem bound {f : τ → ℝ} (hf : Test A B C f) :
    β + ∑ t, p t * f t ≤ log (∑ t, g t) := by
  have ho := (hp.2.2 1 1 1 (by simp) (by simp) (by simp)).1
  simp only [original] at ho
  exact (deduct A B C hp hf).trans
    (GrowthFraction.upper hp.1 hp.2.1 (fun t => by unfold growth; positivity) ho)


include hp in
theorem geometric :
    Controls A (p:=p) (a:=log (∑ t, g t) - β) ∧
    Controls B (p:=p) (a:=log (∑ t, g t) - β) ∧
    Controls C (p:=p) (a:=log (∑ t, g t) - β) := by
  refine ⟨fun f hf => ?_,fun f hf => ?_,fun f hf => ?_⟩
  · simpa only [le_sub_iff_add_le',add_zero] using
      bound A B C hp (combine A B C hf (idle B) (idle C))
  · simpa only [le_sub_iff_add_le',add_zero,zero_add] using
      bound A B C hp (combine A B C (idle A) hf (idle C))
  · simpa only [le_sub_iff_add_le',add_zero,zero_add] using
      bound A B C hp (combine A B C (idle A) (idle B) hf)

include hp in
theorem spans (hn : 0 < n) (S : Finset τ) :
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat A) S ∧
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat B) S ∧
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat C) S := by
  obtain ⟨ha,hb,hc⟩ := geometric A B C hp
  exact ⟨dimension A hn hp.1 ha S,dimension B hn hp.1 hb S,dimension C hn hp.1 hc S⟩

include hid in
theorem combined (hn : 0 < n) :
    ∃ p, Witness A B C p (log (n^3/(4*exp 6))) ∧ (∀ t, n^3 * p t ≤ g t) ∧
      ∀ S : Finset τ, n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat A) S ∧
        n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat B) S ∧
        n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat C) S := by
  obtain ⟨q,hq⟩ := universal A B C hid hn
  have hw : Witness A B C q (log (n^3/(4*exp 6))) := ⟨hq.1,fun t => (hq.2.1 t).1,hq.2.2⟩
  exact ⟨q,hw,fun t => (hq.2.1 t).2,spans A B C hw hn⟩

include hp in
theorem average {κ : Type} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1)
    (f : κ → τ → ℝ) (hf : ∀ i, Test A B C (f i)) :
    β + ∑ t, p t * (∑ i, w i * f i t) ≤ log (∑ t, g t) := by
  have hl := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (bound A B C hp (hf i)) (hw i))
  rw [← sum_mul,hu,one_mul] at hl
  simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul,mul_sum] at hl
  simp only [mul_sum]
  simp_rw [mul_left_comm (p _) (w _)]
  rw [sum_comm]
  exact hl

#print axioms geometric
#print axioms combined
#print axioms average
end
end GrowthFusion.Filter
