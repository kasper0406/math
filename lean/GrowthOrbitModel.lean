import GrowthOrbitEstimate
import GrowthMubFrame

/-! A list with elementary growth, far from the identity as a whole,
which approximates every one-wire match, in all three orientations. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)
variable [Field K] [DecidableEq K] {J : Type} [Fintype J] [Nonempty J]
    {v : K × K → K → ℂ}
local notation "D" => J × K × K
local notation "m" => (Fintype.card J:ℝ)

local notation "f" => family v

omit [DecidableEq K] [Fintype K] [Fintype J] [Nonempty J] in
theorem offsets (s : J → K) (hs : Function.Injective s) (h : (2:K) ≠ 0) :
    Function.Injective (fun j => (0:K) - s j) ∧
    Function.Injective (fun j => s j - 2*s j) ∧
    Function.Injective (fun j => 2*s j - 0) := by
  refine ⟨fun i j he => hs ?_,fun i j he => hs ?_,fun i j he => hs ?_⟩
  · simpa using he
  · dsimp at he
    linear_combination -he
  exact mul_left_cancel₀ h (by simpa using he)

variable [DecidableEq J]
theorem model (F : GrowthMub.Frame v) (s : J → K)
    (hs : Function.Injective s) (h : (2:K) ≠ 0) :
    let x := f (fun _ : J => 0)
    let y := f s
    let z := f (fun j => 2*s j)
    let U := table (n/m) x y z
    (∑ t, growth (((n/m:ℝ):ℂ) • leg (x t) (y t)) (leg (y t) (z t)) (leg (z t) (x t))) =
      n^3 ∧ U.trace = (Fintype.card K:ℂ)^3 ∧
    U.rank ≤ Fintype.card J * Fintype.card K ^ 2 ∧
    n^6 ≤ m*n^2 * (‖U-1‖^2 + n^3) ∧
    accurate m U ∧ accurate m (table (n/m) y z x) ∧ accurate m (table (n/m) z x y) := by
  intro x y z U
  have hn : 0 < n := by positivity
  have hm : 0 < m := by positivity
  obtain ⟨hxy,hyz,hzx⟩ := offsets s hs h
  obtain ⟨hw,ht⟩ := size (n/m) x y z (by positivity)
    (fun t => F.unit _) (fun t => F.unit _) (fun t => F.unit _)
  have hc : Fintype.card D = Fintype.card J * Fintype.card K^2 := by
    simp [sq]
  have hw' : (Fintype.card D:ℝ) * (n/m) = n^3 := by
    rw [hc,Nat.cast_mul,Nat.cast_pow]
    field_simp
  have ht' : U.trace = (Fintype.card K:ℂ)^3 := ht.trans (by exact_mod_cast hw')
  have hr : U.rank ≤ Fintype.card J * Fintype.card K^2 := (rank _ _ _ _).trans_eq hc
  refine ⟨hw.trans hw',ht',hr,(global_error U ht').trans ?_,
    upper _ _ _ F hyz,upper _ _ _ F hzx,upper _ _ _ F hxy⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

#print axioms offsets
#print axioms model
end
end GrowthOrbit
