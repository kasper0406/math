import GrowthJointThree

/-! A common capped law for three set functions with a balanced
phase-bounded representation adapted to all tight flags. -/
namespace GrowthJoint.Three
open Finset
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

local notation "F" => τ → ℝ
local notation "R" => Finset τ → ℝ


theorem scalar (x y z c : ℝ) :
    let q := min c ((x+y+z)/3)
    (q-x)*x + (q-y)*y + (q-z)*z + max (0-((q-x)+(q-y)+(q-z))) 0 * c =
    -((q-x)^2+(q-y)^2+(q-z)^2) := by
  dsimp only
  rcases le_total c ((x+y+z)/3) with h | h
  · rw [min_eq_left h,max_eq_left (by linarith)]
    ring
  rw [min_eq_right h,max_eq_right (by linarith)]
  ring

def Compatible (r s t : R) (c : F) : Prop :=
  ∃ q, q ∈ bases r ∧ q ∈ bases s ∧ q ∈ bases t ∧ q ≤ c

theorem resolve (r s t : R) (c : F) (hr : Rank r) (hs : Rank s) (ht : Rank t)
    (hc : ∀ i, 0 ≤ c i)
    (test : ∀ (x y z a b d : F), Ready r x a → Ready s y b → Ready t z d →
      0 ≤ ∑ i, (a i*x i+b i*y i+d i*z i+max (0-(a i+b i+d i)) 0*c i)) :
    Compatible r s t c := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := triple r s t c hr hs ht hc
  let q := mean x y z c
  have he := test _ _ _ _ _ _ hx hy hz
  let w := fun i => (q i-x i)^2+(q i-y i)^2+(q i-z i)^2
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have he' : (∑ i, w i) ≤ 0 := by
    change 0 ≤ ∑ i, ((q i-x i)*x i + (q i-y i)*y i + (q i-z i)*z i +
      max (0-((q i-x i)+(q i-y i)+(q i-z i))) 0 * c i) at he
    have hh (i) : (q i-x i)*x i + (q i-y i)*y i + (q i-z i)*z i +
        max (0-((q i-x i)+(q i-y i)+(q i-z i))) 0 * c i = -w i :=
      scalar _ _ _ _
    simp only [hh,sum_neg_distrib] at he
    exact neg_nonneg.mp he
  have h0 (i) : q i=x i ∧ q i=y i ∧ q i=z i := by
    have hh := (single_le_sum (f:=w) (fun j _ => hw j) (mem_univ i)).trans he'
    unfold w at hh
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩ <;>
      linarith only [hh,sq_nonneg (q i-x i),sq_nonneg (q i-y i),sq_nonneg (q i-z i)]
  exact ⟨q,(show x=q by exact funext fun i => (h0 i).1.symm) ▸ hx.1,
    (show y=q by exact funext fun i => (h0 i).2.1.symm) ▸ hy.1,
    (show z=q by exact funext fun i => (h0 i).2.2.symm) ▸ hz.1,fun i => min_le_left _ _⟩

open GrowthJoint.Fejer
variable {I : Type*} [Fintype I]

structure Model (I : Type*) [Fintype I] (c x y z a b d : τ → ℝ) where
  μ : I × I × I → ℝ
  f : τ → I × I × I → ℂ
  α : I → ℝ
  β : I → ℝ
  γ : I → ℝ
  nonneg : ∀ p, 0 ≤ μ p
  marginal : Balanced μ 1
  exactness : ∀ p, ∑ i, f i p = (μ p:ℂ)
  phase : ∀ i, PhaseBound (f i) (c i)
  support : ∀ i p, f i p ≠ 0 → a i ≤ α p.1 ∧ b i ≤ β p.2.1 ∧ d i ≤ γ p.2.2
  first : ∑ i, α i = ∑ t, a t*x t
  second : ∑ i, β i = ∑ t, b t*y t
  third : ∑ i, γ i = ∑ t, d t*z t

theorem compatible_of_model (I : Type*) [Fintype I] (r s t : R) (c : F)
    (hr : Rank r) (hs : Rank s) (ht : Rank t) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ (x y z a b d : F), Ready r x a → Ready s y b → Ready t z d →
      Nonempty (Model I c x y z a b d)) :
    Compatible r s t c := by
  apply resolve r s t c hr hs ht hc
  intro x y z a b d hx hy hz
  obtain ⟨M⟩ := hm x y z a b d hx hy hz
  have h := flag M.μ M.f c M.exactness M.nonneg M.phase M.marginal M.α M.β M.γ
    a b d 0 M.support
  rw [mul_zero,one_mul,M.first,M.second,M.third] at h
  simp only [sum_add_distrib]
  exact h

#print axioms resolve
#print axioms compatible_of_model
end
end GrowthJoint.Three
