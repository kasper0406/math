import GrowthAnchorBlock

/-! A bound for arbitrary monomial input maps into a finite group,
given a trace expansion of the point mass at its identity. -/
namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable [Group G] [DecidableEq G] {T : Type} [Fintype T]
    (x y : H → H → G) {I : T → Type} [∀ t, Fintype (I t)]
    (a : T → 𝕜) (ρ : ∀ t, G →ₙ* Matrix (I t) (I t) 𝕜)
    (hr : ∀ z, (∑ t, a t * (ρ t z).trace) = if z = 1 then 1 else 0)

local notation "d" => (fun t => Fintype.card (I t))

include hr

omit [Fintype G] in
theorem resolve (h : H) :
    (test x y 𝕜 h).rank ≤ ∑ t, (d t)^2 * min ((d t)^2) n := by
  let W (t : T) := block (a t) (fun u : J => ρ t (x u.1 u.2.2))
    (fun v => ρ t (y v.2.2 v.2.1)) (fun u => ρ t (y h u.2.1)⁻¹)
    (fun l => ρ t (x l h)⁻¹)
  have he : test x y 𝕜 h = ∑ t, W t := by
    ext ⟨i,k,j⟩ ⟨l,o,m⟩ : 1
    rw [Matrix.sum_apply]
    have hh := hr (x i j * y m o * (y h k)⁻¹ * (x l h)⁻¹)
    simp only [map_mul,one_mul,mul_inv_eq_iff_eq_mul] at hh
    exact hh.symm
  rw [he]
  refine (rank_sum univ W).trans (sum_le_sum fun t _ => ?_)
  exact block_rank _ _ _ _ _

theorem order (hd : Decodes x y) :
    n^5 ≤ (∑ t, (d t)^2 * min ((d t)^2) n) * S := by
  apply hd.order
  intro h
  rw [count x y 𝕜 hd h]
  exact Nat.cast_le.mpr (resolve x y a ρ hr h)

#print axioms resolve
#print axioms order

end
end GrowthAnchor
