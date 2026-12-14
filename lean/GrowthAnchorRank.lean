import GrowthAnchor

namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable [Mul G] [DecidableEq G] (x y : H → H → G)

def test (𝕜 : Type) [Field 𝕜] (h : H) : Matrix J J 𝕜 :=
  of fun u v => if x u.1 u.2.2 * y v.2.2 v.2.1 = x v.1 h * y h u.2.1 then 1 else 0

omit [Fintype G] in
theorem count (𝕜 : Type) [Field 𝕜] (hd : Decodes x y) (h : H) :
    (∑ i, ∑ k, ∑ j, if x i j * y j k = x i h * y h k then (1:ℝ) else 0) =
      ((test x y 𝕜 h).rank:ℝ) := by
  classical
  let r (u : J) := x u.1 u.2.2 * y u.2.2 u.2.1 = x u.1 h * y h u.2.1
  let w (u : J) : 𝕜 := if r u then 1 else 0
  have he : test x y 𝕜 h = diagonal w := by
    ext ⟨i,k,j⟩ ⟨l,o,m⟩ : 1
    rw [diagonal_apply]
    by_cases hf : (i,k,j) = (l,o,m)
    · rw [ite_eq_left hf,hf]
      rfl
    rw [ite_eq_right hf]
    apply ite_eq_right
    intro ht
    obtain ⟨rfl,rfl,rfl⟩ := hd i j k l m o h ht
    exact hf rfl
  rw [he,rank_diagonal,Fintype.card_subtype]
  have hw (u : J) : w u ≠ 0 ↔ r u := by simp [w]
  simp only [hw,← sum_boole,Fintype.sum_prod_type,r]

theorem rank_sum {T I : Type} [Fintype I] (s : Finset T) (X : T → Matrix I I 𝕜) :
    (∑ t ∈ s, X t).rank ≤ ∑ t ∈ s, (X t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    let A := X j
    let B := ∑ t ∈ s, X t
    have hh : (A+B).rank ≤ A.rank+B.rank := by
      let b := Pi.basisFun 𝕜 I
      rw [rank_eq_finrank_range_toLin _ b b,rank_eq_finrank_range_toLin A b b,
        rank_eq_finrank_range_toLin B b b,map_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    exact hh.trans (Nat.add_le_add_left ih _)

#print axioms count

end
end GrowthAnchor
