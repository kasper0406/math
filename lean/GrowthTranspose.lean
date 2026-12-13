import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! Partial transpose estimates for the covariance argument. -/
namespace GrowthTranspose
open Matrix Finset
noncomputable section

variable {I J K : Type*}

def pt (G : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun i j => G (i.1, j.2) (j.1, i.2)

def pair (x : I → ℂ) (y : J → ℂ) : I × J → ℂ :=
  fun i => x i.1 * y i.2

@[simp] theorem pt_pt (G : Matrix (I × J) (I × J) ℂ) : pt (pt G) = G := rfl

theorem pt_adjoint (G : Matrix (I × J) (I × J) ℂ) : (pt G)ᴴ = pt Gᴴ := rfl

private def flip : ((I × J) × I × J) ≃ ((I × J) × I × J) :=
  ⟨fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2)),
   fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2)),fun _ => rfl,fun _ => rfl⟩

variable [Fintype I] [Fintype J] [Fintype K]

def quad (G : Matrix K K ℂ) (z : K → ℂ) := star z ⬝ᵥ (G *ᵥ z)

def mass (z : K → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

def frobSq (G : Matrix K K ℂ) : ℝ := ∑ i, ∑ j, ‖G i j‖ ^ 2

theorem pt_quad (G : Matrix (I × J) (I × J) ℂ) (x : I → ℂ) (y : J → ℂ) :
    quad G (pair x (star y)) = quad (pt G) (pair x y) := by
  simp only [quad, dotProduct, mulVec, mul_sum, ← Fintype.sum_prod_type']
  let f (z : (I × J) × I × J) := star (pair x y z.1) * (pt G z.1 z.2 * pair x y z.2)
  refine Eq.trans ?_ (Equiv.sum_comp flip f)
  apply sum_congr rfl
  intro i _
  simp only [f, flip, Equiv.coe_fn_mk, pair, pt, Matrix.of_apply,
    Pi.star_apply, star_mul, star_star]
  ring

theorem pair_mass (x : I → ℂ) (y : J → ℂ) :
    mass (pair x y) = mass x * mass y := by
  simp only [mass, pair, norm_mul, mul_pow, Fintype.sum_prod_type, sum_mul, mul_sum]
  exact sum_comm

theorem square_quad (G : Matrix K K ℂ) (hg : Gᴴ = G) (z : K → ℂ) :
    quad (G * G) z = ↑(mass (G *ᵥ z)) := by
  unfold quad mass
  rw [← mulVec_mulVec, dotProduct_mulVec, ← hg, ← star_mulVec, hg]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem cauchy (x y : K → ℂ) : ‖star x ⬝ᵥ y‖^2 ≤ mass x * mass y := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [dotProduct, norm_mul, Pi.star_apply, norm_star] using
    norm_sum_le univ (fun i => star (x i) * y i)

/-- The squared modulus version needs only the Hermitian identity, and
does not require positivity of the partially transposed matrix. -/
theorem product_bound (G : Matrix (I × J) (I × J) ℂ) (hg : Gᴴ = G)
    (x : I → ℂ) (y : J → ℂ) (h : mass x * mass y ≤ 1) :
    ‖quad G (pair x (star y))‖^2 ≤
      (quad (pt (pt G * pt G)) (pair x (star y))).re := by
  have ht : (pt G)ᴴ = pt G := by rw [pt_adjoint, hg]
  rw [pt_quad G, pt_quad (pt _), pt_pt, square_quad _ ht, Complex.ofReal_re]
  apply (cauchy _ _).trans
  rw [pair_mass]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h


theorem pt_trace (G : Matrix (I × J) (I × J) ℂ) : (pt G).trace = G.trace := rfl

theorem pt_frob (G : Matrix (I × J) (I × J) ℂ) : frobSq (pt G) = frobSq G := by
  simp only [frobSq, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp flip (fun z => ‖G z.1 z.2‖ ^ 2)

theorem trace_square (G : Matrix K K ℂ) (hg : Gᴴ = G) :
    (G * G).trace = ↑(frobSq G) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobSq, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h : star (G i j) = G j i := congrArg (fun M => M j i) hg
  rw [← h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def witness (G : Matrix (I × J) (I × J) ℂ) := pt (pt G * pt G)

theorem witness_trace (G : Matrix (I × J) (I × J) ℂ) (hg : Gᴴ = G) :
    (witness G).trace = ↑(frobSq G) := by
  rw [witness, pt_trace, trace_square _ (by rw [pt_adjoint, hg]), pt_frob]

theorem witness_adjoint (G : Matrix (I × J) (I × J) ℂ) (hg : Gᴴ = G) :
    (witness G)ᴴ = witness G := by
  rw [witness, pt_adjoint, conjTranspose_mul, pt_adjoint, hg]

def covariance (g : K → ℝ) (z : K → I → ℂ) : Matrix I I ℂ :=
  ∑ t, (g t : ℂ) • vecMulVec (z t) (star (z t))

theorem trace_cov (G : Matrix I I ℂ) (g : K → ℝ) (z : K → I → ℂ) :
    (G * covariance g z).trace = ∑ t, (g t : ℂ) * quad G (z t) := by
  simp only [covariance, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    Matrix.mul_vecMulVec, trace_vecMulVec, smul_eq_mul, quad]
  apply sum_congr rfl
  intro t _
  rw [dotProduct_comm]

private theorem scaled_mass (g : K → ℝ) (hg : ∀ t, 0 ≤ g t) (u : K → ℂ) :
    mass (fun t => (↑(Real.sqrt (g t)) : ℂ) * u t) = ∑ t, g t * ‖u t‖ ^ 2 := by
  apply sum_congr rfl
  intro t _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hg t)]

/-- Nonnegative covariance weights and arbitrary real multipliers.
The choices c = 1 and c = √r give the two estimates used in the proof. -/
theorem weighted_bound (G : Matrix (I × J) (I × J) ℂ) (hg : Gᴴ = G)
    (g c : K → ℝ) (h0 : ∀ t, 0 ≤ g t) (x : K → I → ℂ) (y : K → J → ℂ)
    (h : ∀ t, mass (x t) * mass (y t) ≤ 1) :
    let z := fun t => pair (x t) (star (y t))
    ‖(G * covariance (fun t => g t * c t) z).trace‖^2 ≤
      (∑ t, g t * c t ^ 2) * (witness G * covariance g z).trace.re := by
  intro z
  let a := fun t => (↑(Real.sqrt (g t)) : ℂ) * ↑(c t)
  let b := fun t => (↑(Real.sqrt (g t)) : ℂ) * quad G (z t)
  have he : (G * covariance (fun t => g t * c t) z).trace = star a ⬝ᵥ b := by
    rw [trace_cov, dotProduct]
    apply sum_congr rfl
    intro t _
    simp only [a, b, Pi.star_apply, star_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.ofReal_mul]
    have hs : (↑(Real.sqrt (g t)) : ℂ)^2 = ↑(g t) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (h0 t)]
    rw [← hs]
    ring
  rw [he]
  apply (cauchy a b).trans
  unfold a b
  rw [scaled_mass g h0, scaled_mass g h0, trace_cov, Complex.re_sum]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun t _ => mul_nonneg (h0 t) (sq_nonneg _))
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (product_bound G hg (x t) (y t) (h t)) (h0 t)

open scoped Kronecker

theorem pt_compress (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (G : Matrix (I × J) (I × J) ℂ) :
    pt ((A ⊗ₖ B) * G * (A ⊗ₖ B)) = (A ⊗ₖ Bᵀ) * pt G * (A ⊗ₖ Bᵀ) := by
  ext i j : 1
  simp only [pt, Matrix.of_apply, Matrix.mul_apply, sum_mul, ← Fintype.sum_prod_type']
  let f (z : (I × J) × I × J) :=
    ((A ⊗ₖ Bᵀ) i z.2 * pt G z.2 z.1) * (A ⊗ₖ Bᵀ) z.1 j
  refine Eq.trans ?_ (Equiv.sum_comp flip f)
  apply sum_congr rfl
  intro t _
  simp only [f, flip, Equiv.coe_fn_mk, pt, Matrix.of_apply, kroneckerMap_apply, transpose_apply]
  ring

theorem witness_compress (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (G : Matrix (I × J) (I × J) ℂ) (ha : A * A = A) (hb : B * B = B)
    (h : (A ⊗ₖ B) * G * (A ⊗ₖ B) = G) :
    (A ⊗ₖ B) * witness G * (A ⊗ₖ B) = witness G := by
  let L := A ⊗ₖ Bᵀ
  have hh : L * L = L := by
    unfold L
    rw [← mul_kronecker_mul, ← transpose_mul, ha, hb]
  have hp : L * pt G * L = pt G := by rw [← pt_compress, h]
  have hl : L * pt G = pt G := by
    calc
      _ = L * (L * pt G * L) := by rw [hp]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, hp]
  have hr : pt G * L = pt G := by
    rw [hl] at hp
    exact hp
  have hs : L * (pt G * pt G) * L = pt G * pt G := by
    rw [← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr]
  simpa only [witness, pt_compress, transpose_transpose, L] using congrArg pt hs

#print axioms pt_quad
#print axioms product_bound
#print axioms witness_trace
#print axioms witness_adjoint
#print axioms weighted_bound
#print axioms witness_compress
end
end GrowthTranspose
