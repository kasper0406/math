import GrowthOrbitSigned
import GrowthBasisDualLight

/-! A short sum of unmasked correlations suffices to approximate
the masked test, with a different choice for each input triple. -/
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

open GrowthBasis.Dual

def sample (A B C : L) (S : Finset D) :=
    ∑ t ∈ S, ((raw χ X Y t)ᴴ * A).trace *
      (((raw χ Y Z t)ᴴ * B).trace * ((raw χ Z X t)ᴴ * C).trace)

omit [Fintype J] [Field K] in
theorem basic (A B : L) (ha : ‖A‖ ≤ 1) (hb : ‖B‖=1) :
    ‖(Aᴴ * B).trace‖ ≤ 1 := (trace_bound _ _).trans (by rw [hb,mul_one];exact ha)

include hχ h hxy hyz hzx in
theorem select (A B C : L) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2) :
    ∃ S : Finset D, (S.card:ℝ) ≤ 6/u^2 ∧
      ‖(Pᴴ * term A B C).trace - sample χ X Y Z A B C S‖ ≤
        (u + Real.sqrt (1/n)*m) + 3*(6/u^2)*Real.sqrt (1/n) := by
  have hx := frame_bound χ hχ h X Y hxy
  have hy := frame_bound χ hχ h Y Z hyz
  have hz := frame_bound χ hχ h Z X hzx
  obtain ⟨S,hs,hh⟩ := light hx hy hz A B C ha hb hc u hu hu' (Nat.cast_nonneg _)
  have hn := (le_div_iff₀ (sq_pos_of_pos hu)).mpr hs
  refine ⟨S, hn,?_⟩
  rw [probe,conjTranspose_sum,Finset.sum_mul,trace_sum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh ?_)
  simp only [pairing,sample]
  have hp := perturb S (fun t => basic _ _ (hx.unit t) ha)
    (fun t => basic _ _ (hy.unit t) hb) (fun t => basic _ _ (hz.unit t) hc)
    (fun t => basic _ _ (raw_unit χ X Y t).le ha)
    (fun t => basic _ _ (raw_unit χ Y Z t).le hb)
    (fun t => basic _ _ (raw_unit χ Z X t).le hc)
    (fun t => unmask χ X Y t A ha) (fun t => unmask χ Y Z t B hb)
    (fun t => unmask χ Z X t C hc)
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity))

#print axioms select
end
end GrowthOrbit
