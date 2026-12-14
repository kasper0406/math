import GrowthGridMahler

/-! An arbitrary real or complex grid, viewed along an oriented
segment joining two targets. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}

def segment (E : Finset K) (i k : K) :=
  product (fun _ => k-i) (fun j => i-j) E

def jet (S : Finset K) (i k : K) (r : ℕ) :=
  ((Lagrange.basis S id k).comp (C i+C (k-i)*X)).coeff (r+1)

def rest (S : Finset K) (i k : K) := (S.erase k).erase i

omit [DecidableEq K] in
theorem flip (E : Finset K) (i k : K) : turn (segment E i k) = segment E k i := by
  rw [turn,segment,segment,product,product,Polynomial.prod_comp]
  refine prod_congr rfl fun j _ => ?_
  simp only [line,add_comp,sub_comp,C_comp,mul_comp,X_comp,map_sub]
  ring

theorem identify (hi : i ∈ S) (hne : i ≠ k) :
    (Lagrange.basis S id k).comp (C i+C (k-i)*X) =
      C ((∏ j ∈ rest S i k, (k-j))⁻¹) * (X * segment (rest S i k) i k) := by
  have he : i ∈ S.erase k := mem_erase.mpr ⟨hne,hi⟩
  rw [Lagrange.basis,← mul_prod_erase _ _ he,mul_comp,Polynomial.prod_comp]
  have h0 : (Lagrange.basisDivisor (id k) (id i)).comp (C i + C (k-i)*X) = X := by
    simp only [Lagrange.basisDivisor,id_eq,mul_comp,C_comp,sub_comp,X_comp,
      add_sub_cancel_left,← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),
      map_one,one_mul]
  rw [h0,mul_left_comm (C _),segment,product,← prod_inv_distrib,map_prod,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor,id_eq,mul_comp,C_comp,sub_comp,X_comp,line,map_sub]
  ring

theorem jet_mul (hi : i ∈ S) (hne : i ≠ k) (r : ℕ) :
    jet S i k r * (∏ j ∈ rest S i k, (k-j)) = (segment (rest S i k) i k).coeff r := by
  have he : ∏ j ∈ rest S i k, (k-j) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (mem_erase.mp (mem_erase.mp hj).2).1.symm
  rw [jet,identify hi hne,coeff_C_mul,coeff_X_mul,mul_comm _ (∏ j ∈ rest S i k, (k-j)),
    ← mul_assoc,mul_inv_cancel₀ he,one_mul]

omit [RCLike K] in
theorem rest_rev (S : Finset K) (i k : K) : rest S i k = rest S k i := by
  unfold rest
  exact erase_right_comm

omit [RCLike K] in
theorem rest_card (hi : i ∈ S) (hk : k ∈ S) (hne : i ≠ k) :
    (rest S i k).card = S.card - 2 := by
  rw [rest,card_erase_of_mem (mem_erase.mpr ⟨hne,hi⟩),card_erase_of_mem hk]
  omega

#print axioms flip
#print axioms identify
#print axioms jet_mul
end
end GrowthGrid
