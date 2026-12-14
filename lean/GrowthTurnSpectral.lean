import GrowthTurn

/-! Spectral expansion of each normalized first coefficient matrix.
No ordering is needed. A tail can be any set of directions below
the stated singular-value threshold. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι 𝕜
local notation "V" => Matrix Unit ι 𝕜

def gramA (A : M) := (unitFactor A)ᴴ * unitFactor A

theorem psd (A : M) : (gramA A).PosSemidef := posSemidef_conjTranspose_mul_self _

def Q (A : M) : M := (psd A).isHermitian.eigenvectorUnitary

def sigma (A : M) (i : ι) := Real.sqrt ((psd A).isHermitian.eigenvalues i)

theorem sigma_sq (A : M) (i : ι) :
    sigma A i ^ 2 = (psd A).isHermitian.eigenvalues i :=
  Real.sq_sqrt ((psd A).eigenvalues_nonneg _)

theorem sigma_nonneg (A : M) (i : ι) : 0 ≤ sigma A i := Real.sqrt_nonneg _

theorem unitary (A : M) : Q A * (Q A)ᴴ = 1 :=
  (psd A).isHermitian.eigenvectorUnitary.property.2

theorem unitary' (A : M) : (Q A)ᴴ * Q A = 1 :=
  (psd A).isHermitian.eigenvectorUnitary.property.1

theorem spectral (A : M) :
    (unitFactor A * Q A)ᴴ * (unitFactor A * Q A) =
      diagonal (fun i => (sigma A i ^ 2 : ℝ) : ι → 𝕜) := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (unitFactor A)ᴴ]
  simp only [sigma_sq]
  rw [← Matrix.mul_assoc]
  have he := (psd A).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  exact he

def a (A : M) (i : ι) : V := Matrix.of fun _ j => (unitFactor A * Q A) j i
def c (A : M) (i : ι) : V := Matrix.of fun _ j => (Q A)ᴴ i j

theorem expansion (A : M) (j k : ι) :
    unitFactor A j k = ∑ i, outer (a A i) (c A i) j k := by
  have he : unitFactor A * Q A * (Q A)ᴴ = unitFactor A := by
    rw [Matrix.mul_assoc,unitary,Matrix.mul_one]
  simpa only [Matrix.mul_apply,outer_entry,a,c,Matrix.of_apply]
    using congrArg (fun Z => Z j k) he.symm

omit [DecidableEq ι] in
theorem column_norm (D : M) (i : ι) :
    ‖(Matrix.of fun (_ : Unit) j => D j i : V)‖^2 = RCLike.re ((Dᴴ*D) i i) := by
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique,Matrix.of_apply,Matrix.mul_apply,
    conjTranspose_apply,RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,
    map_sum,RCLike.ofReal_re]

theorem a_norm (A : M) (i : ι) : ‖a A i‖ = sigma A i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sigma_nonneg A i)).mp
  rw [a,column_norm,spectral,diagonal_apply_eq,RCLike.ofReal_re]

theorem c_norm (A : M) (i : ι) : ‖c A i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := column_norm (Q A) i
  rw [unitary',one_apply_eq,RCLike.one_re] at h
  simpa only [GrowthAlignment.rowSquare,Fintype.sum_unique,c,Matrix.of_apply,
    conjTranspose_apply,norm_star,one_pow] using h

theorem sigma_sum (A : M) : ∑ i, sigma A i ^ 2 ≤ 1 := by
  have he : ∑ i, sigma A i ^ 2 = ‖unitFactor A‖^2 := by
    have hu := congrArg (fun Z => RCLike.re Z.trace) (spectral A)
    rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc (unitFactor A),
      unitary,Matrix.mul_one,trace_mul_comm, GrowthExact.square_trace,RCLike.ofReal_re,
      trace_diagonal] at hu
    simpa only [map_sum,RCLike.ofReal_re] using hu.symm
  rw [he]
  by_cases ha : A = 0
  · simp [unitFactor,ha]
  · simp [unit_norm A ha]

def tail (A : M) (S : Finset ι) : M := ∑ i ∈ S, outer (a A i) (c A i)

def mask (S : Finset ι) : M := diagonal (fun i => if i ∈ S then 1 else 0)

theorem tail_matrix (A : M) (S : Finset ι) :
    tail A S = (unitFactor A * Q A) * mask S * (Q A)ᴴ := by
  ext j k
  rw [tail,Matrix.sum_apply,Matrix.mul_apply]
  simp [mask,a,c,outer,mul_diagonal,ite_mul]

theorem tail_cap (A : M) (S : Finset ι) (δ : ℝ) (hd : ∀ i ∈ S, sigma A i ≤ δ) :
    (((δ^2 : ℝ) : 𝕜) • (1 : M) - (tail A S)ᴴ * tail A S).PosSemidef := by
  let L : M := ((δ^2 : ℝ) : 𝕜) • (1 : M) -
    (mask S)ᴴ * diagonal (fun i => ((sigma A i^2 : ℝ) : 𝕜)) * mask S
  have hL : L.PosSemidef := by
    have he : L = diagonal (fun i => ((δ^2 - if i ∈ S then sigma A i^2 else 0 : ℝ) : 𝕜)) := by
      ext i j
      by_cases h : i=j
      · subst j
        by_cases hi : i ∈ S <;> simp [L,mask,hi]
      · simp [L,mask,h]
    rw [he]
    apply PosSemidef.diagonal
    intro i
    apply RCLike.ofReal_nonneg.mpr
    apply sub_nonneg.mpr
    split
    · next hi => exact pow_le_pow_left₀ (sigma_nonneg A i) (hd i hi) _
    · exact sq_nonneg _
  have hx := hL.mul_mul_conjTranspose_same (Q A)
  have he : (tail A S)ᴴ * tail A S =
      Q A * ((mask S)ᴴ * diagonal (fun i => ((sigma A i^2 : ℝ) : 𝕜)) * mask S) * (Q A)ᴴ := by
    rw [tail_matrix,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,← spectral]
    simp only [Matrix.mul_assoc]
  unfold L at hx
  rwa [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    unitary,← he] at hx

theorem tail_trace (A B C : M) (S : Finset ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ S, sigma A i ≤ δ) :
    ∑ i ∈ S, ‖A‖ * RCLike.re (outer (a A i) (c A i) * (B*C)).trace ≤ δ * growth A B C := by
  have h := (RCLike.nonneg_iff.mp
    ((tail_cap A S δ hd).conjTranspose_mul_mul_same B).trace_nonneg).1
  have he : Bᴴ*((tail A S)ᴴ*tail A S*B) = (tail A S*B)ᴴ * (tail A S*B) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [Matrix.mul_assoc Bᴴ,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_smul,he,trace_sub,map_sub,trace_smul,smul_eq_mul,RCLike.re_ofReal_mul,
    trace_mul_comm Bᴴ, GrowthExact.square_trace,RCLike.ofReal_re,trace_mul_comm (tail A S*B)ᴴ,GrowthExact.square_trace,RCLike.ofReal_re,sub_nonneg,← mul_pow] at h
  have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp h
  rw [← Finset.mul_sum,← map_sum,← Matrix.trace_sum,← Matrix.sum_mul]
  change ‖A‖ * RCLike.re (tail A S * (B*C)).trace ≤ _
  rw [← Matrix.mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (GrowthCut.trace_bound _ _) (norm_nonneg _)) ?_
  unfold growth
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

#print axioms expansion
#print axioms sigma_sum
#print axioms tail_trace
end
end GrowthTurn
