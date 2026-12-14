import GrowthRouteMixed

/-! Forgetting internal matrix coordinates by taking the norm of every
fiber preserves growth and dominates matched cyclic absolute sums.
The input coefficient vectors need not factor across the two kinds of indices. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {σ ι I J K ρ : Type}
  [Fintype σ] [Fintype ι] [Fintype I] [Fintype J] [Fintype K] [Fintype ρ]

abbrev AtomMM (σ ι I J K : Type) :=
  Atom ℂ (σ × I × J) ((σ × ι) × J × K) ((σ × ι) × K × I)

/-- Coordinates on the support of the matrix multiplication tensor. -/
def cyclic (v : ρ → AtomMM σ ι I J K) (h : σ) (p : σ × ι × ι) (a : I × J × K) : ℂ :=
  value v ((),(),()) ((p.1,a.1,a.2.1), ((h,p.2.1),a.2.1,a.2.2), ((h,p.2.2),a.2.2,a.1))

def slice (x : Row ℂ (σ × I × J)) (i : σ) : Matrix I J ℝ :=
  Matrix.of fun a b => ‖x () (i,a,b)‖

def envelope (x : Row ℂ (σ × I × J)) : Row ℂ σ :=
  Matrix.of fun _ i => (‖slice x i‖ : ℂ)

theorem norm_envelope (x : Row ℂ (σ × I × J)) : ‖envelope x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [GrowthAlignment.rowSquare,Fintype.sum_prod_type,envelope,slice]

def compress (v : AtomMM σ ι I J K) : Out ℂ σ ι :=
  ⟨envelope v.x, envelope v.y, envelope v.z⟩

theorem cost (v : ρ → AtomMM σ ι I J K) : growth (compress ∘ v) = growth v := by
  simp only [growth,mass,Function.comp_apply,compress,norm_envelope]

/-- Rectangular three-cycle estimate. -/
theorem triangle (X : Matrix I J ℝ) (Y : Matrix J K ℝ) (Z : Matrix K I ℝ) :
    (∑ a : I × J × K, X a.1 a.2.1 * (Y a.2.1 a.2.2 * Z a.2.2 a.1)) ≤
      ‖X‖ * (‖Y‖ * ‖Z‖) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul Y Z) (norm_nonneg X))
  have he : (∑ a : I × J × K, X a.1 a.2.1 * (Y a.2.1 a.2.2 * Z a.2.2 a.1)) =
      ∑ a : I × J, X a.1 a.2 * (Y*Z)ᵀ a.1 a.2 := by
    simp only [Fintype.sum_prod_type,transpose_apply,Matrix.mul_apply,mul_sum]
  have hs (A : Matrix I J ℝ) : ∑ a : I × J, (A a.1 a.2)^2 = ‖A‖^2 := by
    simp [Fintype.sum_prod_type,GrowthAlignment.rowSquare]
  rw [he,← Matrix.frobenius_norm_transpose (Y*Z)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← hs,← hs]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

omit [Fintype σ] [Fintype ι] in
theorem dominate (v : ρ → AtomMM σ ι I J K) (h : σ) (p : σ × ι × ι) :
    (∑ a, ‖cyclic v h p a‖) ≤ ‖entry (compress ∘ v) h p‖ := by
  let X := fun t => slice (v t).x p.1
  let Y := fun t => slice (v t).y (h,p.2.1)
  let Z := fun t => slice (v t).z (h,p.2.2)
  have he : entry (compress ∘ v) h p =
      ((∑ t, ‖X t‖ * (‖Y t‖ * ‖Z t‖) : ℝ) : ℂ) := by
    simp only [entry,value_apply,compress,envelope,Matrix.of_apply,Function.comp_apply,
      Complex.ofReal_sum,Complex.ofReal_mul,X,Y,Z]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  calc
    _ ≤ ∑ a : I × J × K, ∑ t, X t a.1 a.2.1 * (Y t a.2.1 a.2.2 * Z t a.2.2 a.1) := by
      refine sum_le_sum fun a _ => ?_
      simpa only [X,Y,Z,slice,Matrix.of_apply,cyclic,value_apply,norm_mul] using
        norm_sum_le univ (fun t => (v t).x () (p.1,a.1,a.2.1) *
          ((v t).y () ((h,p.2.1),a.2.1,a.2.2) * (v t).z () ((h,p.2.2),a.2.2,a.1)))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => triangle _ _ _

#print axioms dominate
#print axioms cost
end
end GrowthInternal
