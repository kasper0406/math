import GrowthOrbitCancel
import GrowthMubLower

/-! The same list has low rank after cyclic rearrangement, tests well
on every matched wire, and has a costly residual even after completely
recompiling the residual itself. -/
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

variable [Nonempty J] [DecidableEq J]

theorem frontier (s : J → K) (hs : Function.Injective s) (h : (2:K) ≠ 0) :
    ∃ x y z : D → K → ℂ,
    let U := table (n/m) x y z
    (∑ t, growth (((n/m:ℝ):ℂ) • leg (x t) (y t)) (leg (y t) (z t)) (leg (z t) (x t))) =
      n^3 ∧ U.trace = (Fintype.card K:ℂ)^3 ∧
    U.rank ≤ Fintype.card J * Fintype.card K ^ 2 ∧
    n^6 ≤ R * (‖U-1‖^2 + n^3) ∧
    accurate m U ∧ accurate m (table (n/m) y z x) ∧ accurate m (table (n/m) z x y) ∧
    (∀ (T : Type) (A B C : T → L) [Fintype T],
       U + ∑ i, term (A i) (B i) (C i) = 1 →
       ∀ u : ℝ, 0 < u → 2*(1/n) ≤ u^2 →
       2*n^3 * ((1-1/n)^3 - 2*m/n) ≤ factor n m u * ∑ i, growth (A i) (B i) (C i)) ∧
    ∃ A B C : D ⊕ (K × K × K) → L, U + ∑ i, term (A i) (B i) (C i) = 1 ∧
      (∑ i, growth (A i) (B i) (C i)) = 2*n^3 := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hp : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  let x := family (chirp ψ) (fun _ : J => 0)
  let y := family (chirp ψ) s
  let z := family (chirp ψ) (fun i => 2*s i)
  obtain ⟨hw,ht,hr,hg,hx,hy,hz⟩ := model (GrowthMub.frame ψ hp h) s hs h
  refine ⟨x,y,z,hw,ht,hr,hg,hx,hy,hz,?_,?_⟩
  · intro T A B C _ he u hu hu'
    obtain ⟨hxy,hyz,hzx⟩ := offsets s hs h
    exact penalty ψ hp h (fun _ => 0) s (fun i => 2*s i) hxy hyz hzx u hu hu' A B C he
  obtain ⟨A,B,C,he,hc⟩ := cancel (fun t => ((n/m:ℝ):ℂ) • leg (x t) (y t))
    (fun t => leg (y t) (z t)) (fun t => leg (z t) (x t))
  exact ⟨A,B,C,he,hc.trans ((congrArg (· + n^3) hw).trans (two_mul _).symm)⟩

#print axioms frontier
end
end GrowthOrbit
