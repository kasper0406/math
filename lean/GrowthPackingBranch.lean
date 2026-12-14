import GrowthPackingCost

/-! Exterior nodes add with signs, but the sum of their magnitudes
grows exponentially. Work after clearing a single parameter pole. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i : ℕ}

def targets (w : ℕ) := Ioc 0 w
def grid (w d : ℕ) := range (w+d+1)

theorem disjoint (w d) : Disjoint (targets w) (rest w d) := by
  rw [disjoint_left]
  simp only [targets,rest,nodes,mem_insert,mem_Ioc]
  omega

theorem all_nodes (w d) : targets w ∪ rest w d = grid w d := by
  ext j
  simp only [targets,rest,nodes,grid,mem_union,mem_insert,mem_Ioc,mem_range]
  omega

def cleared (w d i k : ℕ) (R : 𝕜[X]) :=
  C (((k:𝕜)-i) * eval (k:𝕜) (cardPoly 𝕜 (targets w) i)) *
    (cardPoly 𝕜 (grid w d) k).comp (C (i:𝕜)+X) + X^2*R

theorem shift (p : 𝕜[X]) (a : 𝕜) :
    (p.comp (C a + X)).coeff 1 = eval a (derivative p) := by
  have hh := coeff_derivative (p.comp (C a + X)) 0
  rw [coeff_zero_eq_eval_zero,derivative_comp] at hh
  simpa [eval_comp] using hh.symm

theorem branch (w d i k : ℕ) (R : 𝕜[X]) :
    (cleared w d i k R).coeff 1 = tangent 𝕜 (targets w) (grid w d) i k := by
  rw [cleared,coeff_add,coeff_C_mul,shift,coeff_X_pow_mul',ite_eq_right (by decide : ¬2 ≤ 1),
    add_zero]
  rfl

theorem exact_node (hi : i ∈ targets w) {k : ℕ} (hk : k ∈ rest w d) (R : 𝕜[X]) :
    (cleared w d i k R).coeff 1 = eval (i:𝕜) (cardPoly 𝕜 (rest w d) k) := by
  rw [branch,← all_nodes,complement (disjoint w d) hi hk]

theorem signed (hi : i ∈ targets w) (R : ℕ → 𝕜[X]) (d : ℕ) :
    ∑ k ∈ grid w d, (cleared w d i k (R k)).coeff 1 = 1 := by
  rw [← all_nodes,sum_union (disjoint w d)]
  have he (k) (hk : k ∈ targets w) : (cleared w d i k (R k)).coeff 1 = 0 := by
    rw [branch,tangent]
    by_cases h : i=k
    · simp [h]
    simp [off h hk]
  rw [sum_eq_zero he,zero_add]
  refine (sum_congr rfl fun k hk => exact_node hi hk (R k)).trans ?_
  unfold cardPoly
  rw [← eval_finsetSum,Lagrange.sum_basis Nat.cast_injective.injOn
    (show (rest w d).Nonempty from ⟨0,mem_insert_self _ _⟩),eval_one]

theorem exponential (hi : i ∈ targets w) (R : ℕ → 𝕜[X]) (d : ℕ) :
    (i:ℝ) * (2^d - 1) ≤ (w+d:ℕ) * ∑ k ∈ nodes w d, ‖(cleared w d i k (R k)).coeff 1‖ := by
  have ht (r : ℕ) (hr : r ∈ range d) :
      (i:ℝ) * (d.choose (r+1)) ≤
        (w+d:ℕ) * ‖(cleared w d i (w+(r+1)) (R (w+(r+1)))).coeff 1‖ := by
    have hh := mem_range.mp hr
    have hk : w+(r+1) ∈ rest w d := mem_insert_of_mem
      (show w+(r+1) ∈ nodes w d by simp only [nodes,mem_Ioc]; omega)
    rw [exact_node hi hk]
    exact exterior 𝕜 (by omega) (by omega) (mem_Ioc.mp hi).2
  have hh := sum_le_sum ht
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  have hs : (∑ r ∈ range d, (d.choose (r+1):ℝ)) = 2^d - 1 := by
    have h := Nat.sum_range_choose d
    rw [sum_range_succ',Nat.choose_zero_right] at h
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast h.symm) |>.symm
  rw [hs] at hh
  refine hh.trans_eq (congrArg (fun z : ℝ => (w+d:ℕ)*z) ?_)
  refine sum_bij' (fun r _ => w+(r+1)) (fun k _ => k-w-1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [nodes,mem_range,mem_Ioc]; intros
  all_goals first | trivial | omega

#print axioms branch
#print axioms signed
#print axioms exponential
end
end GrowthPacking
