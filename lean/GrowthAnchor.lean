import GrowthMaskOrder

/-! A rank count for one convolution with arbitrary multiplication. -/
namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable [Mul G] {x y : H → H → G}
/-- A label used by a required product can only be reused by products
for that very same output. There is no requirement on unused labels. -/
def Decodes (x y : H → H → G) : Prop :=
  ∀ i j k l m o h, x i j * y m o = x l h * y h k → i=l ∧ j=m ∧ k=o

omit [Fintype G] in
/-- The total number of collisions of required products is at most n R. -/
theorem Decodes.collisions [DecidableEq G] (hd : Decodes x y) {R : ℕ} (ht : ∀ h : H, ∑ i, ∑ k, ∑ j,
      (if x i j * y j k = x i h * y h k then (1:ℝ) else 0) ≤ R) :
    (∑ l, ∑ k, ∑ h, ∑ i, ∑ o, ∑ j,
      if x i j * y j o = x l h * y h k then (1:ℝ) else 0) ≤
      (Fintype.card H:ℝ)*R := by
  classical
  have he (l k h : H) :
      (∑ i, ∑ o, ∑ j, if x i j * y j o = x l h * y h k then (1:ℝ) else 0) =
      ∑ j, if x l j * y j k = x l h * y h k then (1:ℝ) else 0 := by
    refine (sum_eq_single l ?_ (by simp)).trans (sum_eq_single k ?_ (by simp))
    · intro i _ hi
      refine sum_eq_zero fun o _ => sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => hi (hd i j k l j o h ha).1
    · intro o _ ho
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => ho (hd l j k l j o h ha).2.2.symm
  have hb := sum_le_sum (s:=univ) (fun h _ => ht h)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hb
  simp only [he]
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun l _ => ?_
  exact sum_comm

theorem Decodes.order [DecidableEq G] (hd : Decodes x y) {R : ℕ} (ht : ∀ h : H, ∑ i, ∑ k, ∑ j,
      (if x i j * y j k = x i h * y h k then (1:ℝ) else 0) ≤ R) :
    Fintype.card H ^ 5 ≤ R * Fintype.card G := by
  classical
  by_cases hn : Nonempty H
  · let t (p : H × H × H) := x p.1 p.2.2 * y p.2.2 p.2.1
    have hh := GrowthMask.multiplicity t (fun _ => 1)
    simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
      Nat.cast_mul,Fintype.sum_prod_type,t] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_right (hd.collisions ht) (by positivity))
    have ht : (Fintype.card H:ℝ)^5 ≤ (R:ℝ)*(Fintype.card G:ℝ) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
      convert hb using 1 <;> ring
    exact_mod_cast ht
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp


#print axioms Decodes.order

end
end GrowthAnchor
