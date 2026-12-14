import GrowthFilterFrame

/-! A padding obstruction to strict contraction of every nonzero label. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ

local notation "R" => τ ⊕ ((ι × ι) ⊕ (ι × ι))
variable (A B C : τ → Matrix ι ι ℂ)
local notation "tag" => (fun j : I => (Sum.inr (Sum.inl j) : R))

def pad : R → M := Sum.elim A (Sum.elim unit unit)
def signed : R → M := Sum.elim A (Sum.elim unit (fun j => -unit j))

variable [Fintype τ]

omit [DecidableEq ι] in
theorem size : (Fintype.card R : ℝ) = Fintype.card τ + 2 * n^2 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul]
  ring

theorem preserves :
    (∑ t, term (pad A t) (pad B t) (signed C t)) = ∑ t, term (A t) (B t) (C t) := by
  have hh (X : M) : term X X (-X) = -term X X X := by
    ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
    simp [term_apply]
  simp [Fintype.sum_sum_type,pad,signed,hh]

theorem increase :
    (∑ t, growth (pad A t) (pad B t) (signed C t)) =
      (∑ t, growth (A t) (B t) (C t)) + 2 * n^2 := by
  simp [Fintype.sum_sum_type,pad,signed,growth,unit_norm]
  ring

omit [Fintype τ] in
theorem obstruction {f : R → ℝ} (hf : Test (pad A) (pad B) (signed C) f) :
    ∑ j : I, f (tag j) ≤ 0 := by
  obtain ⟨L,P,Q,hl,hp,hq,h⟩ := hf
  obtain ⟨x,hx,hL⟩ := basis L hl
  obtain ⟨y,hy,hP⟩ := basis P hp
  obtain ⟨z,hz,hQ⟩ := basis Q hq
  have hh (j : I) : x j + y j + z j ≤ -f (tag j) := by
    apply exp_le_exp.mp
    rw [exp_add,exp_add]
    have he := h (tag j)
    simp only [growth,pad,signed,Sum.elim_inr,Sum.elim_inl,unit_norm,one_mul] at he
    exact (mul_le_mul (mul_le_mul (hL j) (hP j) (by positivity) (by positivity))
      (hQ j) (by positivity) (by positivity)).trans he
  have hc := sum_le_sum (s:=univ) (fun j _ => hh j)
  simp only [sum_add_distrib,hx,hy,hz,sum_neg_distrib] at hc
  linarith

omit [Fintype τ] in
theorem barrier (hn : 0 < n) {σ : Type} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (f : σ → R → ℝ) (hf : ∀ s, Test (pad A) (pad B) (signed C) (f s))
    {d : ℝ} (hd : ∀ t, 0 < growth (pad A t) (pad B t) (signed C t) →
      d ≤ ∑ s, w s * f s t) : d ≤ 0 := by
  have he (j : I) := hd (tag j) (by simp [pad,signed,growth,unit_norm])
  have hg := sum_le_sum (s:=univ) (fun j _ => he j)
  rw [sum_comm] at hg
  simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← mul_sum] at hg
  apply nonpos_of_mul_nonpos_right _ (show 0 < n*n by positivity)
  exact hg.trans (sum_nonpos (fun s _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw s) (obstruction A B C (hf s))))

#print axioms size
#print axioms preserves
#print axioms increase
#print axioms obstruction
#print axioms barrier

end
end GrowthFilter
