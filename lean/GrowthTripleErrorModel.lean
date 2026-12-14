import GrowthTripleErrorTensor

/-! The additional label can carry the full residual. No independent
expansion of that error tensor is needed. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def enlarged : Option τ → D → ℂ
  | none => extra A B C X Y Z
  | some t => atom A B C X Y Z t

def allowance (ε : ℝ) : Option τ → ℝ
  | none => n^2 * ε
  | some t => g t/n

variable (hn : 0 < (Fintype.card ι : ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ (Fintype.card ι : ℝ)^3 * ε^2)
include hn hε he

theorem aug_model [DecidableEq τ] (x y z a b d : Option τ → ℝ)
    (hx : Ready (aug (flat A)) x a) (hy : Ready (aug (flat B)) y b)
    (hz : Ready (aug (flat C)) z d) :
    Nonempty (Model I (allowance A B C ε) x y z a b d) := by
  obtain ⟨P,α,hP,ht,hα',hα⟩ := aug_adapted (flat A) x a hx
  obtain ⟨Q,β,hQ,hu,hβ',hβ⟩ := aug_adapted (flat B) y b hy
  obtain ⟨R,γ,hR,hv,hγ',hγ⟩ := aug_adapted (flat C) z d hz
  refine ⟨⟨mass P Q R,enlarged A B C P Q R,α,β,γ,fun p => by unfold mass; positivity,
    marginals P Q R hP hQ hR hn,?_,?_,?_,ht,hu,hv⟩⟩
  · intro p
    rw [Fintype.sum_option]
    exact identity _ _ _ _ _ _ p
  · intro t
    cases t with
    | none => exact extra_phase A B C P Q R hP hQ hR hn hε he
    | some t => exact phase A B C P Q R hP hQ hR t
  · intro t p h
    cases t with
    | none => exact ⟨hα' _,hβ' _,hγ' _⟩
    | some t =>
      obtain ⟨h₁,h₂,h₃⟩ := support A B C P Q R t p h
      exact ⟨hα _ _ h₁,hβ _ _ h₂,hγ _ _ h₃⟩

theorem aug_common [DecidableEq τ] :
    Compatible (aug (flat A)) (aug (flat B)) (aug (flat C)) (allowance A B C ε) := by
  apply compatible_of_model (ι × ι) _ _ _ _ (aug_rank _) (aug_rank _) (aug_rank _)
    _ (aug_model A B C hn hε he)
  intro t
  cases t <;> simp only [allowance,growth] <;> positivity

#print axioms aug_common
end
end GrowthTriple
