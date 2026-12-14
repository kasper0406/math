import GrowthAnchorGroup

namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable [Mul G] [DecidableEq G] {x y : H → H → G}
def active (x y : H → H → G) :=
  univ.image (fun p : J => x p.1 p.2.2 * y p.2.2 p.2.1)

theorem Decodes.support (hd : Decodes x y) {R : ℕ} (ht : ∀ h : H, ∑ i, ∑ k, ∑ j,
      (if x i j * y j k = x i h * y h k then (1:ℝ) else 0) ≤ R) :
    Fintype.card H ^ 5 ≤ R * (active x y).card := by
  classical
  by_cases hn : Nonempty H
  · let t (p : H × H × H) := x p.1 p.2.2 * y p.2.2 p.2.1
    have hh := GrowthMask.multiplicity t (fun z => if z ∈ active x y then 1 else 0)
    have hm (p : J) : t p ∈ active x y := mem_image.mpr ⟨p,mem_univ _,rfl⟩
    have hc : (∑ z : G, (if z ∈ active x y then (1:ℝ) else 0)^2) =
        ((active x y).card:ℝ) := by
      simp only [ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter]
      simp
    rw [hc] at hh
    simp only [hm,ite_true] at hh
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
      Nat.cast_mul,Fintype.sum_prod_type,t] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_right (hd.collisions ht) (by positivity))
    have ht : (Fintype.card H:ℝ)^5 ≤ (R:ℝ)*((active x y).card:ℝ) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
      convert hb using 1 <;> ring
    exact_mod_cast ht
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp




#print axioms Decodes.support

end
end GrowthAnchor
