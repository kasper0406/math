import GrowthOrbitPartial

/-! No accuracy assumption on the initial sublist. The choice of atoms
can repeat arbitrary labels, with arbitrary nonnegative multipliers. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
local notation "n" => (Fintype.card K:ℝ)
local notation "m" => (Fintype.card J:ℝ)
local notation "R" => (m*n^2)
local notation "D" => J × K × K
local notation "L" => Matrix K K ℂ
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
variable (χ : AddChar K ℂ) (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (X Y Z : J → K)
local notation "f" => family (chirp χ)
variable (hxy : Function.Injective (fun j => X j - Y j))
    (hyz : Function.Injective (fun j => Y j - Z j))
    (hzx : Function.Injective (fun j => Z j - X j))
local notation "P" => probe (dict χ X Y) (dict χ Y Z) (dict χ Z X)

variable {W U : Type} [Fintype W] [Fintype U]
include hχ h hxy hyz hzx in
theorem pressure (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2) (A B C : U → L)
    (he : ∑ i, term (A i) (B i) (C i) = 1) :
    ∑ i, |Complex.re (Pᴴ * term (A i) (B i) (C i)).trace| ≤
      R + factor n m u * (∑ i, growth (A i) (B i) (C i)) - stretch n u ^3 * n^3 := by
  have hh := aggregate (frame_bound χ hχ h X Y hxy) (frame_bound χ hχ h Y Z hyz)
    (frame_bound χ hχ h Z X hzx) (stretch n u ^3) (factor n m u)
    (by unfold stretch; positivity) (le_add_of_nonneg_right (by positivity))
    (dual χ hχ h X Y Z hxy hyz hzx u hu hu') A B C he
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← sq] at hh
  exact hh

omit [Fintype J] [DecidableEq K] in
theorem raw_trace (t : D) :
    (term (raw χ X Y t) (raw χ Y Z t) (raw χ Z X t)).trace = 1 := by
  unfold raw family
  rw [triple,trace_kronecker,trace_kronecker,proj_trace _ (GrowthMub.unit χ _),
    proj_trace _ (GrowthMub.unit χ _),proj_trace _ (GrowthMub.unit χ _),one_mul,one_mul]

include hχ h hxy hyz hzx in
theorem retention (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2)
    (l : W → D) (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) (A B C : U → L)
    (he : (∑ i, term ((w i:ℂ) • raw χ X Y (l i))
      (raw χ Y Z (l i)) (raw χ Z X (l i))) + ∑ i, term (A i) (B i) (C i) = 1) :
    stretch n u ^3 * (n^3 - ∑ i, w i) +
      2*((∑ i, w i)*((1-1/n)^3-m/n)-R) ≤ factor n m u * ∑ i, growth (A i) (B i) (C i) := by
  have hh := retained (frame_bound χ hχ h X Y hxy) (frame_bound χ hχ h Y Z hyz)
    (frame_bound χ hχ h Z X hzx) (sees χ hχ h X Y hxy) (sees χ hχ h Y Z hyz)
    (sees χ hχ h Z X hzx) (raw_trace χ X Y Z) _ _ (dual χ hχ h X Y Z hxy hyz hzx u hu hu')
    l w hw A B C he
  have hn : 0 < n := by positivity
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← sq,
    show R*(1/n)^3=m/n by field_simp] at hh
  exact hh

#print axioms pressure
#print axioms raw_trace
#print axioms retention
end
end GrowthOrbit
