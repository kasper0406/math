import GrowthFusionPacked

/-! Each block may be charged by an arbitrary re-expansion of its
aggregate tensor, even if it uses an entirely different label set. -/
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] (P : τ → σ) (B0 : σ → ℝ)
local notation "fiber" => (fun s => univ.filter (fun t => P t = s))

variable {η : Type} [Fintype η] (A' B' C' : η → Matrix ι ι ℂ)

omit [Fintype τ] [Fintype η] [DecidableEq ι] in
theorem exchange (S : Finset τ) (T : Finset η)
    (he : ∑ t ∈ S, term (A t) (B t) (C t) = ∑ t ∈ T, term (A' t) (B' t) (C' t)) (p : D) :
    ∑ t ∈ S, GrowthTriple.atom A B C X Y Z t p =
      ∑ t ∈ T, GrowthTriple.atom A' B' C' X Y Z t p := by
  have hh (q : D) : ∑ t ∈ S, flat A t q.1 * (flat B t q.2.1 * flat C t q.2.2) =
      ∑ t ∈ T, flat A' t q.1 * (flat B' t q.2.1 * flat C' t q.2.2) := by
    obtain ⟨⟨i,j⟩,⟨k,l⟩,a',b'⟩ := q
    have hu := congrArg (fun L => L (i,k,a') (b',j,l)) he
    simpa only [Matrix.sum_apply,term_apply,flat] using hu
  simp only [GrowthTriple.atom,GrowthTriple.distribute,← sum_div,← mul_sum]
  rw [sum_comm (s:=S),sum_comm (s:=T)]
  simp only [← mul_sum,hh]

omit [Fintype σ] [Fintype η] in
theorem replacement (T : σ → Finset η)
    (he : ∀ s, ∑ t ∈ fiber s, term (A t) (B t) (C t) =
       ∑ t ∈ T s, term (A' t) (B' t) (C' t)) :
    Response A B C P (fun s => ∑ t ∈ T s, growth (A' t) (B' t) (C' t)) := by
  refine ⟨fun s => sum_nonneg (fun _ _ => by unfold growth; positivity),?_⟩
  intro X Y Z hx hy hz s x y z he' hf' hg'
  simp_rw [exchange A B C X Y Z A' B' C' _ _ (he s),sum_mul]
  rw [sum_comm,sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
    GrowthTriple.phase A' B' C' X Y Z hx hy hz t x y z he' hf' hg')

omit [Fintype η] in
include hid in
theorem recomposed (T : σ → Finset η)
    (he : ∀ s, ∑ t ∈ fiber s, term (A t) (B t) (C t) =
       ∑ t ∈ T s, term (A' t) (B' t) (C' t)) (hn : 0 < n) :
    ∃ p, Witness A B C p (log (n^3/(12*exp 7))) ∧ (∀ t, n^3 * p t ≤ 3*g t) ∧
      ∀ s, n^3 * ∑ t ∈ fiber s, p t ≤ ∑ t ∈ T s, growth (A' t) (B' t) (C' t) :=
  grouped A B C hid P _ (replacement A B C P A' B' C' T he) hn

#print axioms replacement
#print axioms recomposed
end
end GrowthFusion.Filter
