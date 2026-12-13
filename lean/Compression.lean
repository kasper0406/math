import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

open Module
namespace Compression
noncomputable section

/-!
The space K indexes the high singular vectors. B and C hold the bad
coordinates for the two compressed isometries. U and V are the matched
singular frames. P represents V* R V, and S the high singular values.
The hypotheses on bad dimensions and good vectors are inputs from the
trace estimates in the paper. No upper bound on the high values is used.
-/
variable {K B C X Y : Type}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem compress (τ : ℝ) (ht : 0 < τ)
    (M E : X →ₗ[ℂ] Y) (Q : Y →ₗ[ℂ] Y) (R : X →ₗ[ℂ] X)
    (U : K →ₗ[ℂ] Y) (V : K →ₗ[ℂ] X) (P S : K →ₗ[ℂ] K)
    (b : K →ₗ[ℂ] B) (c : K →ₗ[ℂ] C)
    (db : 10 * finrank ℂ B ≤ finrank ℂ K)
    (dc : 10 * finrank ℂ C ≤ finrank ℂ K)
    (iso : ∀ x, ‖V x‖ = ‖x‖)
    (decomp : ∀ x, M (R (V x)) = U (S (P x)) + E (R (V x)))
    (tail : ∀ x, E (V x) = 0)
    (small : ∀ z, ‖E z‖ ≤ τ * ‖z‖)
    (large : ∀ z, τ * ‖z‖ ≤ ‖S z‖)
    (contract : ∀ z, ‖Q z‖ ≤ ‖z‖)
    (right : ∀ x, b x = 0 → 99 / 100 * ‖x‖ ≤ ‖P x‖ ∧
        ‖R (V x) - V x‖ ≤ 1 / 10 * ‖x‖)
    (left : ∀ y, c y = 0 → 99 / 100 * ‖y‖ ≤ ‖Q (U y)‖) :
    ∃ W : Submodule ℂ K, 4 * finrank ℂ K ≤ 5 * finrank ℂ W ∧
      ∀ x ∈ W, 4 / 5 * τ * ‖V x‖ ≤ ‖Q (M (R (V x)))‖ := by
  let f := b.prod (c.comp (S.comp P))
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have h := (LinearMap.range f).finrank_le
    rw [finrank_prod] at h
    have e := f.finrank_range_add_finrank_ker
    omega
  · intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have hb : b x = 0 := congrArg Prod.fst hz
    have hc : c (S (P x)) = 0 := congrArg Prod.snd hz
    obtain ⟨hp,hr⟩ := right x hb
    have he := small (R (V x) - V x)
    rw [map_sub, tail x, sub_zero] at he
    have err := (contract _).trans (he.trans (mul_le_mul_of_nonneg_left hr ht.le))
    have top := left _ hc
    have lower := (mul_le_mul_of_nonneg_left hp ht.le).trans (large _)
    have h := norm_le_norm_add_norm_sub
      (Q (U (S (P x))) + Q (E (R (V x)))) (Q (U (S (P x))))
    rw [add_sub_cancel_left] at h
    rw [iso, decomp, map_add]
    linarith [mul_nonneg ht.le (norm_nonneg x)]

#print axioms compress
end
end Compression
