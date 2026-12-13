import GrowthCyclic
import GrowthSplit
import GrowthOverlap

/-! The rearrangement from a column tensor to a square coefficient
matrix preserves the full Frobenius pairing. -/
namespace GrowthShuffle
open Matrix GrowthFrame GrowthCyclic GrowthLow GrowthExact Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

abbrev Block (ι : Type*) := Matrix (ι × ι) ((ι × ι) × (ι × ι)) ℂ

def square (M : Block ι) : Matrix (ι × ι × ι) (ι × ι × ι) ℂ :=
  Matrix.of fun i j => M (i.1,j.2.1) ((i.2.1,j.2.2),(i.2.2,j.1))

def order (ι : Type*) :
    ((ι × ι × ι) × (ι × ι × ι)) ≃ ((ι × ι) × ((ι × ι) × (ι × ι))) where
  toFun x := ((x.1.1,x.2.2.1),((x.1.2.1,x.2.2.2),(x.1.2.2,x.2.1)))
  invFun x := ((x.1.1,x.2.1.1,x.2.2.1),(x.2.2.2,x.1.2,x.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairing (M N : Block ι) :
    (square M * (square N)ᴴ).trace = (M*Nᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (order ι) (fun x => M x.1 x.2 * star (N x.1 x.2))

theorem norm_square (M : Block ι) : ‖square M‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (order ι) (fun x => ‖M x.1 x.2‖^2)

omit [Fintype ι] in
theorem square_block (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ) (hg : ∀ t,0 ≤ g t) :
    square (block g (flat A) (flat B) (flat C)) =
      ∑ t, (g t : ℂ) • term (A t) (B t) (C t) := by
  ext ⟨i,j,k⟩ ⟨l,m,q⟩ : 1
  simp only [square,Matrix.of_apply,block_apply g hg,flat,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,term_apply,RCLike.ofReal_eq_complex_ofReal]

omit [Fintype ι] in
theorem square_restricted [DecidableEq τ] (u v w : Rows ι τ)
    (g : τ → ℝ) (hg : ∀ t,0 ≤ g t) (J : Finset τ) :
    square (block (fun t => if t ∈ J then g t else 0)
      (flat (arm u v)) (flat (arm v w)) (flat (arm w u))) =
      GrowthOverlap.partialSum g u v w J := by
  rw [square_block _ _ _ _ (by intro t; split; exact hg _; exact le_rfl)]
  simp only [GrowthOverlap.partialSum,GrowthOverlap.atom,arm,apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_smul,zero_smul,sum_ite_mem,univ_inter]
  rfl

omit [Fintype τ] in
theorem flat_project (A : τ → Matrix ι ι ℂ) (U V : Matrix ι ι ℂ) :
    physical U V * flat A = flat (fun t => U * A t * V) := by
  ext ⟨i,j⟩ t : 1
  simp only [physical,flat,Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kronecker_apply, transpose_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  ring

omit [Fintype τ] in
theorem arm_project (u v : Rows ι τ) (U V : Matrix ι ι ℂ) (hu : Uᴴ=U) :
    physical U V * flat (arm u v) =
      flat (arm (fun t => u t * U) (fun t => v t * V)) := by
  rw [flat_project]
  apply congrArg flat
  funext t
  simp only [arm,conjTranspose_mul,hu,Matrix.mul_assoc]

variable [DecidableEq ι]

theorem good_overlap [DecidableEq τ] (u v w : Rows ι τ)
    (g : τ → ℝ) (hg : ∀ t,0 ≤ g t) (J : Finset τ) :
    let A := flat (arm u v)
    let B := flat (arm v w)
    let C := flat (arm w u)
    let W := block (fun t => if t ∈ J then g t else 0) A B C
    ‖GrowthOverlap.partialSum g u v w J‖ = ‖W‖ ∧
    ‖W‖^2 ≤ (W * (block g A B C)ᴴ).trace.re := by
  intro A B C W
  have he : square W = GrowthOverlap.partialSum g u v w J := square_restricted u v w g hg J
  have he' : square (block g A B C) = GrowthOverlap.partialSum g u v w univ :=
    square_block (arm u v) (arm v w) (arm w u) g hg
  refine ⟨by rw [← he,norm_square],?_⟩
  have h := GrowthOverlap.overlap g u v w J univ hg (subset_univ _)
  rw [← he, ← he',norm_square,pairing] at h
  exact h

omit [Fintype τ] [DecidableEq ι] in
theorem contract (A B C : Mat ι) (hA : Aᴴ=A) (ha : A*A=A)
    (hB : Bᴴ=B) (hb : B*B=B) (hC : Cᴴ=C) (hc : C*C=C) (M : Block ι) :
    ‖A * M * (B ⊗ₖ C)ᵀ‖ ≤ ‖M‖ := by
  have hh : (B ⊗ₖ C)ᵀᴴ = (B ⊗ₖ C)ᵀ := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_kronecker,hB,hC]
  have hi : (B ⊗ₖ C)ᵀ * (B ⊗ₖ C)ᵀ = (B ⊗ₖ C)ᵀ := by
    rw [← transpose_mul, ← mul_kronecker_mul,hb,hc]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := GrowthFrame.proj_contract _ hh hi (A*M)ᴴ
  rw [← hh,← conjTranspose_mul,frobenius_norm_conjTranspose,frobenius_norm_conjTranspose] at he
  exact he.trans (GrowthFrame.proj_contract _ hA ha _)

theorem exact_norm (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ) (hg : ∀ t,0 ≤ g t)
    (hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)
    (U V W : Matrix ι ι ℂ) (k : ℝ) (hU : GrowthCaps.Projector U k)
    (hV : GrowthCaps.Projector V k) (hW : GrowthCaps.Projector W k) :
    ‖block g (physical U V * flat A) (physical V W * flat B)
      (physical W U * flat C)‖ ≤ Real.sqrt ((Fintype.card ι : ℝ)^3) := by
  obtain ⟨hp,hi⟩ := physical_proj U V hU.1 hU.2.1 hV.1 hV.2.1
  obtain ⟨hq,hj⟩ := physical_proj V W hV.1 hV.2.1 hW.1 hW.2.1
  obtain ⟨hr,hk⟩ := physical_proj W U hW.1 hW.2.1 hU.1 hU.2.1
  rw [block_project]
  refine (contract _ _ _ hp hi hq hj hr hk _).trans ?_
  rw [← norm_square,square_block A B C g hg,hid]
  apply Real.le_sqrt_of_sq_le
  have he := congrArg RCLike.re (GrowthFrame.rect_trace
    (1 : Matrix (ι × ι × ι) (ι × ι × ι) ℂ))
  rw [conjTranspose_one,Matrix.one_mul,trace_one,RCLike.natCast_re,
    RCLike.ofReal_re, Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul] at he
  exact le_of_eq (he.symm.trans (by ring))

#print axioms pairing
#print axioms good_overlap
#print axioms exact_norm
end
end GrowthShuffle
