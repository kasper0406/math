import GrowthAnchorRank

/-! Flattening one trace block, with the last input taking at most n values. -/
namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable {I : Type} [Fintype I] (a : 𝕜)
  (A B C : H × H × H → Matrix I I 𝕜) (D : H → Matrix I I 𝕜)
local notation "d" => Fintype.card I

def block : Matrix J J 𝕜 := of fun u v => a * (A u * B v * C u * D v.1).trace

theorem fourth : (block a A B C D).rank ≤ d^2 * d^2 := by
  let X : Matrix J ((I × I) × I × I) 𝕜 :=
    of fun u p => a * A u p.1.1 p.2.2 * C u p.2.1 p.1.2
  let Y : Matrix ((I × I) × I × I) J 𝕜 :=
    of fun p v => B v p.2.2 p.2.1 * D v.1 p.1.2 p.1.1
  have he : block a A B C D = X*Y := by
    ext u v : 1
    simp only [block,X,Y,of_apply,Matrix.trace,diag_apply,Matrix.mul_apply,sum_mul,mul_sum,
      Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  simpa only [Fintype.card_prod,sq] using
    (rank_mul_le_left X Y).trans (rank_le_card_width X)

theorem second : (block a A B C D).rank ≤ d^2 * n := by
  classical
  let Z : Matrix J ((I × I) × H) 𝕜 :=
    of fun u p => a * (C u * D p.2 * A u) p.1.1 p.1.2
  let Y : Matrix ((I × I) × H) J 𝕜 :=
    of fun p v => if p.2 = v.1 then B v p.1.2 p.1.1 else 0
  have he : block a A B C D = Z*Y := by
    ext u v : 1
    rw [Matrix.mul_apply]
    simp only [block,Z,Y,of_apply,Fintype.sum_prod_type,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true]
    rw [trace_mul_cycle,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
    rw [Matrix.trace,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  simpa only [Fintype.card_prod,sq] using
    (rank_mul_le_left Z Y).trans (rank_le_card_width Z)

theorem block_rank : (block a A B C D).rank ≤ d^2 * min (d^2) n := by
  rw [mul_min]
  exact le_min (fourth a A B C D) (second a A B C D)

#print axioms block_rank

end
end GrowthAnchor
