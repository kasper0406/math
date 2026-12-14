import GrowthFilterSpan

/-! The filter law automatically obeys all three ordinary span bounds.
We keep the entropy slack in the quantitative version. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (X : Matrix (ι × ι) (ι × ι) ℂ) (hX : Orth X) (J : Finset (ι × ι)) (s : ℝ)

variable [Fintype τ] (A : τ → Matrix ι ι ℂ) {p : τ → ℝ} {a : ℝ}

def Controls {p : τ → ℝ} {a : ℝ} : Prop := ∀ f, Leg A f → (∑ t, p t * f t) ≤ a

include hX in
theorem proximity (hn : 0 < n) (hs : 0 ≤ s) (S : Finset τ) (b : ℝ)
    (hb : ∀ t ∈ S, (1 - exp (-s)^2) * outside X J (flat A t) ≤
      (exp (-b)^2 - exp (-s)^2) * ‖A t‖^2)
    (hp : ∑ t, p t = 1) (ha : Controls A (p:=p) (a:=a)) :
    b * ∑ t ∈ S, p t ≤ s * J.card / n^2 + a := by
  classical
  have hh := ha _ (near X hX J s A hn hs S b hb)
  simpa only [mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_mem,univ_inter,
    ← sum_mul,hp,one_mul,offset,sub_le_iff_le_add',mul_comm b] using hh

theorem dimension (hn : 0 < n) (hp : ∑ t, p t = 1) (ha : Controls A (p:=p) (a:=a))
    (S : Finset τ) : n^2 * ∑ t ∈ S, p t ≤ GrowthFraction.dim (flat A) S := by
  obtain ⟨Y,K,hY,hK,h⟩ := coordinates A S
  have he (s : ℝ) (hs : 0 ≤ s) :=
    proximity Y hY K s A hn hs S s (fun t ht => by rw [h t ht];simp) hp ha
  by_contra! hlt
  have hd : 0 < ∑ t ∈ S, p t - K.card / n^2 := by
    rw [hK,sub_pos,div_lt_iff₀ (by positivity),mul_comm]
    exact hlt
  let s := (|a| + 1) / (∑ t ∈ S, p t - K.card / n^2)
  have hs : s * (∑ t ∈ S, p t - K.card / n^2) = |a| + 1 := div_mul_cancel₀ _ hd.ne'
  rw [mul_sub,← mul_div_assoc] at hs
  have hh := he s (by unfold s; positivity)
  linarith [le_abs_self a]

variable (B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
def slack (q : τ → ℝ) : ℝ :=
  GrowthFraction.entropy q + (∑ t, q t * log (g t)) - log (n^3)

theorem controls (hp : Law A B C p) :
    Controls A (p:=p) (a:=slack A B C p) ∧ Controls B (p:=p) (a:=slack A B C p) ∧
      Controls C (p:=p) (a:=slack A B C p) := by
  refine ⟨fun f hf => ?_,fun f hf => ?_,fun f hf => ?_⟩
  · simpa only [slack,le_sub_iff_add_le',add_zero] using
      penalty A B C hp (combine A B C hf (idle B) (idle C))
  · simpa only [slack,le_sub_iff_add_le',add_zero,zero_add] using
      penalty A B C hp (combine A B C (idle A) hf (idle C))
  · simpa only [slack,le_sub_iff_add_le',zero_add] using
      penalty A B C hp (combine A B C (idle A) (idle B) hf)

theorem ranks (hn : 0 < n) (hp : Law A B C p) (S : Finset τ) :
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat A) S ∧
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat B) S ∧
    n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat C) S := by
  obtain ⟨ha,hb,hc⟩ := controls A B C hp
  exact ⟨dimension A hn hp.1 ha S,dimension B hn hp.1 hb S,dimension C hn hp.1 hc S⟩

#print axioms proximity
#print axioms dimension
#print axioms controls
#print axioms ranks

end
end GrowthFilter
