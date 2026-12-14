import SmithRootLeaves

/-! A split characteristic-two form is integrally equivalent to W.
The corresponding shear of its square works before splitting. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] [CharP K 2] (v : Valuation K ℝ≥0)

def split (t : K) : Matrix D D K := !![1,0;t,1]

theorem split_self (t : K) : split t * split t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [split,Matrix.mul_apply,Fin.sum_univ_succ,D,
    CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem split_bounded (t : K) (ht : v t ≤ 1) (i j : D) : v (split t i j) ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [split,ht]

theorem split_val (t : K) :
    physicalMap (leaves (split t)) (funVal (t^2)) = funVal 0 := by
  funext x
  rw [single_map,explicit]
  have he : (fun i : L => x (some i)) = ![x (some 0),x (some 1),x (some 2)] := by
    funext j
    fin_cases j <;> rfl
  rw [he,slice_formula]
  generalize x (some 0) = i
  generalize x (some 1) = j
  generalize x (some 2) = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [split,pencil,direct,Matrix.mul_apply,Fin.sum_univ_succ,D,CharTwo.add_self_eq_zero]
  all_goals ring_nf; simp [CharTwo.two_eq_zero]

theorem shear_self (s : K) : shear s * shear s = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,J,Fintype.sum_prod_type,shear,D,Fin.sum_univ_succ,
      Matrix.one_apply,CharTwo.add_self_eq_zero]
  grind

omit [CharP K 2] in
theorem shear_bounded (s : K) (hs : v s ≤ 1) (i j : J) : v (shear s i j) ≤ 1 := by
  simp only [shear,SmithMixed.Flag.Inseparable.shift,Matrix.of_apply,Matrix.one_apply]
  split_ifs <;> simp [hs]

set_option maxHeartbeats 4000000 in
theorem shear_val (s : K) :
    physicalMap (leaves (shear s)) (physicalProduct (funVal s) (funVal s)) =
      physicalProduct (funVal s) (funVal 0) := by
  funext x
  rw [square_map]
  simp [square,SmithMixed.act,Price.Chart.prod,form,SmithMixed.Flag.Inseparable.coeff,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ,physicalProduct,explicit]
  rcases hx : x (some 0) with ⟨i,a⟩
  rcases hy : x (some 1) with ⟨j,b⟩
  rcases hz : x (some 2) with ⟨k,c⟩
  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by ring,CharTwo.two_eq_zero,mul_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [shear,SmithMixed.Flag.Inseparable.shift,direct]
  all_goals
    ring_nf
    simp [CharTwo.two_eq_zero,h4,Matrix.one_apply]
  all_goals
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [CharTwo.two_eq_zero]

#print axioms split_val
#print axioms shear_val
end
end SmithGauge.InseparableStar.Root
