import GrowthPulse
import GrowthMaskCollision

/-! A decoder can retain any nonnegative subweight of its amplitudes.
This version does not assume exactness or a label separation condition. -/
namespace GrowthPulse
namespace Decoder
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
  (x y : H → H → G) (w : H → H → G → ℝ)
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card G:ℝ)
local notation "J" => H × H × H

def slice (h : H) : Matrix H H ℂ :=
  of fun k l => (w k l (x l h + y h k):ℂ)

def signal := ∑ i, ∑ k, ∑ j, Real.sqrt (w k i (x i j + y j k)) * w k i (x i j + y j k)

def energy := ∑ u : J, ∑ v : J, w u.2.1 v.1 (x u.1 u.2.2 + y v.2.2 v.2.1)^2

variable [DecidableEq G] [DecidableEq H]

def test (h : H) : Matrix J J ℂ :=
  of fun u v => if x u.1 u.2.2 + y v.2.2 v.2.1 = x v.1 h + y h u.2.1
    then slice x y w h u.2.1 v.1 else 0

theorem rank (h : H) :
    (test x y w h).rank ≤ Fintype.card G * (slice x y w h).rank := by
  let L (g : G) : Matrix J H ℂ := of fun u k =>
    if u.2.1=k ∧ x u.1 u.2.2 - y h k = g then 1 else 0
  let R (g : G) : Matrix H J ℂ := of fun l v =>
    if l=v.1 ∧ x l h - y v.2.2 v.2.1 = g then 1 else 0
  have he : test x y w h = ∑ g, L g * slice x y w h * R g := by
    ext ⟨i,k,j⟩ ⟨l,o,m⟩
    simp only [test,of_apply,Matrix.sum_apply,Matrix.mul_apply,L,R,ite_mul,mul_ite,
      zero_mul,mul_zero,one_mul,mul_one,ite_and]
    simp only [sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
    by_cases hc : x i j + y m o = x l h + y h k
    · have hh := sub_eq_sub_iff_add_eq_add.mpr hc
      simp [hc,hh]
    have hh := mt (sub_eq_sub_iff_add_eq_add.mp) hc
    simp [hc,hh]
  rw [he]
  refine (GrowthSpill.rank_sum _ _).trans ?_
  have hh (g) := (rank_mul_le_left (L g * slice x y w h) (R g)).trans
    (rank_mul_le_right (L g) (slice x y w h))
  simpa using sum_le_sum (s:=univ) (fun g _ => hh g)

omit [Fintype G] in
theorem bound (h : H) : ‖test x y w h‖^2 ≤ energy x y w := by
  rw [GrowthPulse.norm_sq,energy]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  simp only [test,slice,of_apply]
  split
  · rename_i he
    rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

#print axioms rank
#print axioms bound
end
end Decoder
end GrowthPulse
