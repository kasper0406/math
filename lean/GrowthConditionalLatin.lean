import GrowthConditionalLaw
import GrowthLatinSize

/-! The translated Latin lists at R⁴ = n⁹ fail the conditional test. -/
namespace GrowthLatin
open Matrix GrowthTriple GrowthFilter GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "T" => J × ι × ι
variable (s : J → ι)

omit [Nonempty J] in
theorem necessary {q : T × ι × ι → ℝ}
    (h : GrowthConditional.Pair first (second s) (third s) q) : n ≤ m := by
  let p := fun t : T => (Fintype.card (ι × ι):ℝ) * q (t,0,0)
  have he := h.2 (0,0)
  have hp : ∑ t, p t = 1 := he.1.1
  have ha (t) : n * p t ≤ 1 := GrowthSlice.point _ _ he t
  have hb (j : J) (i k : ι) (hn : (i,k) ≠ (0,-s j)) : p (j,i,k) = 0 := by
    have hc : third s (j,i,k) 0 0 = 0 := by
      have hh : ((0:ι),0) ≠ (i+k+s j,i) := by
        intro hh
        obtain ⟨hl,hr⟩ := Prod.mk.injEq _ _ _ _ |>.mp hh
        subst i
        rw [zero_add] at hl
        exact hn (Prod.ext rfl (eq_neg_of_add_eq_zero_left hl.symm))
      exact ite_eq_right hh
    have hz : GrowthConditional.twoY (second s) (third s) (0,0) (j,i,k) = 0 := by
      ext a b
      simp [GrowthConditional.twoY,hc]
    have hu := (he.1.2.1 (j,i,k)).2
    dsimp only at hu
    rw [hz,norm_zero,mul_zero] at hu
    exact le_antisymm (nonpos_of_mul_nonpos_right hu (by exact_mod_cast Fintype.card_pos))
      (he.1.2.1 (j,i,k)).1
  have hh : ∑ t, n * p t ≤ ∑ _ : J, (1:ℝ) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun j _ => ?_
    rw [sum_eq_single (0,-s j)]
    · exact ha _
    · rintro ⟨i,k⟩ _ hn
      rw [hb j i k hn,mul_zero]
    simp
  simpa only [← Finset.mul_sum,hp,sum_const,card_univ,nsmul_eq_mul,mul_one] using hh

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nontrivial G]

theorem rejection : ¬∃ q, GrowthConditional.Pair first (second (shift (G:=G))) (third shift) q := by
  rintro ⟨q,h⟩
  have he := necessary _ h
  have hh := Fintype.one_lt_card (α:=G)
  have ht : Fintype.card G < Fintype.card (Side G) := by
    simp only [Side,Fintype.card_prod]
    exact lt_mul_of_one_lt_right (by omega) (one_lt_mul_of_lt_of_le hh
      (one_lt_mul_of_lt_of_le hh hh.le).le)
  exact (not_le_of_gt ht) (by exact_mod_cast he)

#print axioms necessary
#print axioms rejection
end
end GrowthLatin
