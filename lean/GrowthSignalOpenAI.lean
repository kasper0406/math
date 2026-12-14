import GrowthSignalShared
import GrowthFusionOpenAI

/-! The two non-shared legs in the unpadded map of OpenAI Proposition 3.1.
Only unit frequency phases are used. Interpolation radii may vary. -/
namespace GrowthSignal
namespace OpenAI
open Matrix GrowthRoute.Direct GrowthFusion Finset
noncomputable section

variable {q b : ℕ} {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
local notation "M" => Matrix I I ℂ
local notation "n" => (Fintype.card I:ℝ)
local notation "H" => W q b

def level (h : H) := ∑ l, ((h l).val^2 + 2*(h l).val)

theorem level_le (h : H) : level h ≤ q * (b^2+2*b) := by
  have he (l) : (h l).val^2+2*(h l).val ≤ b^2 + 2*b :=
    Nat.add_le_add (Nat.pow_le_pow_left (h l).isLt.le _) (Nat.mul_le_mul_left _ (h l).isLt.le)
  simpa only [level,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun l _ => he l)

def tag (h : H) : Fin (q*(b^2+2*b)+1) := ⟨_,Nat.lt_succ_of_le (level_le h)⟩

theorem level_int (h t : H) : (∑ l, dy h t l) + ∑ l, dz h t l = -(level h:ℤ) := by
  unfold level
  rw [← sum_add_distrib,Nat.cast_sum,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [dy,dz,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  ring

variable (z : U → Fin q → ℂ) (u : U → ℂ)

def left (r : U) (h t : H) := mode (z r) (u r) (fy h t) (dy h t)
def right (r : U) (h t : H) := mode (z r) (u r) (fz t) (dz h t)

omit [Fintype U] in
theorem pair_modulus (hz : ∀ r l, ‖z r l‖ = 1) (hu : ∀ r, u r ≠ 0) (t : H) (r : U) (h : H) :
    ‖left z u r h t * right z u r h t‖ = ‖u r‖ ^ (-(level h:ℤ)) := by
  have hn : ‖u r‖ ≠ 0 := norm_ne_zero_iff.mpr (hu r)
  simp only [left,right,mode,norm_mul,norm_prod,norm_zpow,hz,_root_.one_zpow,prod_const_one,one_mul]
  rw [← zpow_add₀ hn, level_int]

theorem expanded (X : U → Matrix I I ℂ) (B C : H → Matrix I I ℂ)
    (hz : ∀ r l, ‖z r l‖ = 1) (hu : ∀ r, u r ≠ 0)
    (ht : ∀ t, resolves X B C (fun r h => left z u r h t * right z u r h t) 1) :
    ((b:ℝ)^q)^2*n^8 ≤ (literal X B C (left z u) (right z u))^2 *
      ((q:ℝ)*((b:ℝ)^2+2*b)+1) := by
  have hh := types X B C (left z u) (right z u)
    (fun r (v : Fin (q*(b^2+2*b)+1)) => ‖u r‖ ^ (-(v.val:ℤ)))
    (fun _ => 1) tag
    (fun t r h => by rw [mul_one]; exact pair_modulus z u hz hu t r h) ht
  simpa [GrowthRoute.Direct.W] using hh

#print axioms pair_modulus
#print axioms expanded
end
end OpenAI
end GrowthSignal
