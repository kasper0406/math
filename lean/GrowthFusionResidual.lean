import GrowthFusionException
import GrowthTripleErrorTensor

/-! A group can be charged by the Frobenius norm of the aggregate
coefficient tensor. No replacement decomposition is required. -/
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

open scoped Kronecker

def aggregate (S : Finset τ) (p : D) : ℂ :=
  ∑ t ∈ S, flat A t p.1 * (flat B t p.2.1 * flat C t p.2.2)

def radius (S : Finset τ) : ℝ := √(n^3 * ∑ p, ‖aggregate A B C S p‖^2)

omit [Fintype τ] [DecidableEq ι] in
theorem transport (S : Finset τ) (p : D) :
    (∑ t ∈ S, GrowthTriple.atom A B C X Y Z t p) =
      star (target X Y Z p) * ((X ⊗ₖ (Y ⊗ₖ Z)) *ᵥ aggregate A B C S) p / (n:ℂ) := by
  simp only [GrowthTriple.atom,GrowthTriple.distribute,← sum_div,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,mulVec,dotProduct,aggregate,kroneckerMap_apply,GrowthTriple.linear]

omit [Fintype τ] in
include hX hY hZ in
theorem radius_phase (S : Finset τ) :
    PhaseBound (fun p => ∑ t ∈ S, GrowthTriple.atom A B C X Y Z t p) (radius A B C S/n) := by
  intro x y z hx hy hz
  apply (norm_sum_le _ _).trans
  simp only [transport,norm_mul,hx,hy,hz,mul_one,norm_div,norm_star,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n),← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖target X Y Z p‖)
    (fun p => ‖((X ⊗ₖ (Y ⊗ₖ Z)) *ᵥ aggregate A B C S) p‖)
  rw [GrowthTriple.total _ _ _ hX hY hZ,(hX.prod (hY.prod hZ)).energy] at hh
  exact le_sqrt_of_sq_le hh

omit [Fintype σ] in
theorem distances : Response A B C P (fun s => radius A B C (fiber s)) :=
  ⟨fun _ => sqrt_nonneg _,fun X Y Z hx hy hz s => radius_phase A B C X Y Z hx hy hz (fiber s)⟩

omit [Fintype σ] in
theorem cheaper (hr : Response A B C P B0) :
    Response A B C P (fun s => min (B0 s) (radius A B C (fiber s))) := by
  refine ⟨fun s => le_min (hr.1 s) (sqrt_nonneg _),?_⟩
  intro X Y Z hx hy hz s
  dsimp only
  rcases le_total (B0 s) (radius A B C (fiber s)) with h|h
  · rw [min_eq_left h]
    exact hr.2 X Y Z hx hy hz s
  rw [min_eq_right h]
  exact radius_phase A B C X Y Z hx hy hz _

include hid in
theorem joint (hn : 0 < n) :
    ∃ p, Witness A B C p (log (n^3/(12*exp 7))) ∧ (∀ t, n^3 * p t ≤ 3*g t) ∧
      (∀ s, n^3 * ∑ t ∈ fiber s, p t ≤
        min (∑ t ∈ fiber s, g t) (radius A B C (fiber s))) ∧
      ∀ S : Finset τ, n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat A) S ∧
        n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat B) S ∧
        n^2 * (∑ t ∈ S, p t) ≤ GrowthFraction.dim (flat C) S := by
  have hr := replacement A B C P A B C fiber (fun _ => rfl)
  obtain ⟨p,hp,hc,hb⟩ := grouped A B C hid P _ (cheaper A B C P _ hr) hn
  exact ⟨p,hp,hc,hb,spans A B C hp hn⟩

#print axioms radius_phase
#print axioms distances
#print axioms joint
end
end GrowthFusion.Filter
