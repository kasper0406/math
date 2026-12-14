import GrowthPackingGrid

/-! A binomial lower bound for each exterior node. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i : ℕ}

theorem separation (𝕜 : Type*) [RCLike 𝕜] (i j : ℕ) :
    ‖(i:𝕜)-j‖ = (sep i j:ℝ) := by
  have he (a b : ℕ) (h : b ≤ a) : ‖(a:𝕜)-b‖ = ((a-b:ℕ):ℝ) := by
    rw [← Nat.cast_sub h,← RCLike.ofReal_natCast,RCLike.norm_ofReal,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rcases le_total j i with h|h
  · rw [he i j h,sep,Nat.sub_eq_zero_of_le h,add_zero]
  rw [norm_sub_rev,he j i h,sep,Nat.sub_eq_zero_of_le h,zero_add]

theorem magnitude (𝕜 : Type*) [RCLike 𝕜] (S : Finset ℕ) (i k : ℕ) :
    ‖eval (i:𝕜) (cardPoly 𝕜 S k)‖ =
      (↑(∏ j ∈ S.erase k, sep i j) : ℝ) / ↑(∏ j ∈ S.erase k, sep k j) := by
  simp only [cardPoly,Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,
    eval_sub,eval_X,norm_prod,norm_mul,norm_inv,separation,prod_mul_distrib,
    prod_inv_distrib,Nat.cast_prod,div_eq_mul_inv]
  ring

theorem exterior (𝕜 : Type*) [RCLike 𝕜] (hr : 0 < r) (hd : r ≤ d) (hi : i ≤ w) :
    (i:ℝ) * d.choose r ≤ (w+d:ℕ) * ‖eval (i:𝕜) (cardPoly 𝕜 (rest w d) (w+r))‖ := by
  let S := (nodes w d).erase (w+r)
  have he : (rest w d).erase (w+r) = insert 0 S := by
    ext j
    simp only [rest,S,mem_erase,mem_insert,nodes,mem_Ioc]
    omega
  have h0 : 0 ∉ S := by simp [S,nodes]
  have hp : 0 < ∏ j ∈ S, sep (w+r) j := by
    rw [denominator hr hd]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hh : (d.choose r) * (∏ j ∈ S,sep (w+r) j) ≤ ∏ j ∈ S,sep i j := by
    rw [binomial hr hd]
    refine Finset.prod_le_prod fun j hj => ?_
    have hj' := (mem_Ioc.mp (mem_erase.mp hj).2).1
    unfold sep
    omega
  rw [magnitude,he,prod_insert h0,prod_insert h0,
    show sep i 0 = i by simp [sep],show sep (w+r) 0 = w+r by simp [sep],
    ← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast (Nat.mul_pos (show 0 < w+r by omega) hp))).mpr
  norm_cast
  calc
    _ = (w+r)*i*(d.choose r * (∏ j ∈ S,sep (w+r) j)) := by ring
    _ ≤ (w+d)*i*(∏ j ∈ S,sep i j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_left hd _)) hh
    _ = _ := by ring

#print axioms magnitude
#print axioms exterior
end
end GrowthPacking
