import GrowthSpectralFrame

/-! A low leg acts on the flattening of the other two legs.
All matrix norms in this file are Frobenius norms. -/
namespace GrowthLow
open Matrix GrowthFrame GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I J K τ : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype τ]

theorem rectBound (M N : Matrix I J 𝕜) :
    RCLike.re (M * Nᴴ).trace ≤ ‖M‖ * ‖N‖ := by
  by_cases hm : M = 0
  · simp [hm]
  by_cases hn : N = 0
  · simp [hn]
  have h := sq_nonneg ‖(‖N‖ : 𝕜) • M - (‖M‖ : 𝕜) • N‖
  rw [rect_diff, norm_smul,norm_smul,RCLike.norm_ofReal,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg M), abs_of_nonneg (norm_nonneg N),
    conjTranspose_smul,RCLike.star_def,RCLike.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul] at h
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hn))
  linarith only [h]

def Cap [DecidableEq I] (c : ℝ) (U : Matrix I τ 𝕜) : Prop :=
  ((c : 𝕜) • (1 : Matrix I I 𝕜) - U*Uᴴ).PosSemidef

theorem rightAction [DecidableEq I] {c : ℝ} {U : Matrix I τ 𝕜}
    (hu : Cap c U) (M : Matrix J I 𝕜) :
    ‖M * U‖^2 ≤ c * ‖M‖^2 := by
  unfold Cap at hu
  have h := (RCLike.nonneg_iff.mp
    (hu.mul_mul_conjTranspose_same M).trace_nonneg).1
  have he : M * (U * Uᴴ) * Mᴴ = M*U*(M*U)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rwa [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    he,trace_sub, trace_smul,smul_eq_mul,map_sub,RCLike.re_ofReal_mul,
    rect_trace,rect_trace,RCLike.ofReal_re,RCLike.ofReal_re,sub_nonneg] at h

theorem leftAction [DecidableEq I] {c : ℝ} {U : Matrix I τ 𝕜}
    (hc : 0 ≤ c) (hu : Cap c U) (M : Matrix τ J 𝕜) :
    ‖U * M‖^2 ≤ c * ‖M‖^2 := by
  let V := U * M
  have h := rightAction hu Vᴴ
  rw [frobenius_norm_conjTranspose] at h
  have e := rectBound (Vᴴ*U) Mᴴ
  rw [conjTranspose_conjTranspose,Matrix.mul_assoc, trace_mul_comm,
    show U*M = V from rfl,rect_trace,RCLike.ofReal_re,frobenius_norm_conjTranspose] at e
  have hn := mul_nonneg hc (sq_nonneg ‖M‖)
  rcases (sq_nonneg ‖V‖).eq_or_lt with hv | hv
  · exact hv.ge.trans hn
  apply le_of_mul_le_mul_left _ hv
  have he := pow_le_pow_left₀ (sq_nonneg _) e 2
  rw [mul_pow] at he
  linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg ‖M‖)]

def weighted (g : τ → ℝ) (A : Matrix I τ 𝕜) : Matrix I τ 𝕜 :=
  Matrix.of fun i t => (Real.sqrt (g t) : 𝕜) * A i t

def pair (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) : Matrix (J × K) τ 𝕜 :=
  Matrix.of fun jk t => B jk.1 t * C jk.2 t

def block (g : τ → ℝ) (A : Matrix I τ 𝕜) (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) :
    Matrix I (J × K) 𝕜 :=
  weighted g A * (weighted g (pair B C))ᵀ

def Subunit (A : Matrix I τ 𝕜) : Prop := ∀ t, (∑ i, ‖A i t‖^2) ≤ 1

omit [Fintype I] [Fintype J] [Fintype K] in
theorem block_apply (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A : Matrix I τ 𝕜)
    (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) (i : I) (j : J) (k : K) :
    block g A B C i (j,k) = ∑ t, (g t : 𝕜) * (A i t * (B j t * C k t)) := by
  rw [block,Matrix.mul_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [weighted, pair, Matrix.of_apply, transpose_apply]
  have h : (Real.sqrt (g t) : 𝕜)^2 = g t := by
    rw [← RCLike.ofReal_pow, Real.sq_sqrt (hg _)]
  linear_combination A i t * B j t * C k t * h

theorem pair_bound (g : τ → ℝ) (B : Matrix J τ 𝕜) {C : Matrix K τ 𝕜}
    (hc : Subunit C) :
    ‖weighted g (pair B C)‖^2 ≤ ‖weighted g B‖^2 := by
  rw [rowSquare, rowSquare, Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  simp only [weighted,pair, Matrix.of_apply, ← mul_assoc, norm_mul,mul_pow,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (hc t)

theorem low_block [DecidableEq I] {g : τ → ℝ} {A : Matrix I τ 𝕜}
    {B : Matrix J τ 𝕜} {C : Matrix K τ 𝕜} {c d : ℝ} (hc : 0 ≤ c)
    (ha : Cap c (weighted g A)) (hb : ‖weighted g B‖^2 ≤ d) (hC : Subunit C) :
    ‖block g A B C‖ ≤ Real.sqrt (c*d) := by
  apply Real.le_sqrt_of_sq_le
  refine (leftAction hc ha (weighted g (pair B C))ᵀ).trans ?_
  rw [frobenius_norm_transpose]
  exact mul_le_mul_of_nonneg_left ((pair_bound g B hC).trans hb) hc

theorem swap_near (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A : Matrix I τ 𝕜)
    (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) :
    ‖block g A B C‖ = ‖block g B A C‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [rowSquare, Fintype.sum_prod_type, block_apply g hg]
  rw [sum_comm]
  simp only [mul_left_comm (B _ _) (A _ _)]

theorem cycle (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A : Matrix I τ 𝕜)
    (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) :
    ‖block g A B C‖ = ‖block g C A B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [rowSquare, Fintype.sum_prod_type, block_apply g hg]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_left_comm (C _ _) (A _ _), mul_comm (C _ _) (B _ _)]

def residual (g : τ → ℝ) (A a : Matrix I τ 𝕜) (B b : Matrix J τ 𝕜)
    (C d : Matrix K τ 𝕜) := block g A B C - block g a b d

theorem cycle_diff (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A a A' a' : Matrix I τ 𝕜)
    (B b B' b' : Matrix J τ 𝕜) (C d C' d' : Matrix K τ 𝕜) :
    ‖residual g A a B b C d - residual g A' a' B' b' C' d'‖ =
    ‖residual g C d A a B b - residual g C' d' A' a' B' b'‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [rowSquare, residual, Matrix.sub_apply, Fintype.sum_prod_type, block_apply g hg]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm, mul_assoc, mul_left_comm]

structure Clip [DecidableEq I] (g : τ → ℝ) (c d : ℝ) (A a : Matrix I τ 𝕜) : Prop where
  orig : Subunit A
  sub : Subunit a
  mass : ‖weighted g a‖^2 ≤ d
  cap : Cap c (weighted g (A-a))

omit [Fintype I] [Fintype J] [Fintype K] in
theorem split_diff (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A a A' a' : Matrix I τ 𝕜)
    (B b : Matrix J τ 𝕜) (C k : Matrix K τ 𝕜) :
    residual g A a B b C k - residual g A' a' B b C k =
      block g (A-A') (B-b) C + block g (A-A') b (C-k) +
      (block g (A-a) b k - block g (A'-a') b k) := by
  ext i ⟨j,l⟩
  simp only [residual, Matrix.add_apply, Matrix.sub_apply,block_apply g hg, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : τ → ℝ} {c d : ℝ} {A a A' a' : Matrix I τ 𝕜}
  {B b B' b' : Matrix J τ 𝕜} {C k C' k' : Matrix K τ 𝕜}

/-- Change one leg. Use a neighboring low leg first, then bound the
remaining two terms using the small mass of a neighboring high leg. -/
theorem one_change (hg : ∀ t, 0 ≤ g t) (hc : 0 ≤ c)
    (hA : Clip g c d A a) (hA' : Clip g c d A' a')
    (hB : Clip g c d B b) (hC : Clip g c d C k)
    (he : ‖weighted g (A-A')‖^2 ≤ d) :
    ‖residual g A a B b C k - residual g A' a' B b C k‖ ≤ 4 * Real.sqrt (c*d) := by
  rw [split_diff g hg]
  have h1 : ‖block g (A-A') (B-b) C‖ ≤ Real.sqrt (c*d) := by
    rw [swap_near g hg]
    exact low_block hc hB.cap he hC.orig
  have h2 : ‖block g (A-A') b (C-k)‖ ≤ Real.sqrt (c*d) := by
    rw [cycle g hg]
    exact low_block hc hC.cap he hB.sub
  have h3 := low_block hc hA.cap hB.mass hC.sub
  have h4 := low_block hc hA'.cap hB.mass hC.sub
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) ((norm_sub_le _ _).trans (add_le_add h3 h4)))
  exact h.trans (by linarith)

/-- A telescoping bound outside the all-high block. It suffices that each
high column family has small mass, that each complementary covariance
is capped, and that corresponding legs have small weighted difference. -/
theorem telescope (hg : ∀ t, 0 ≤ g t) (hc : 0 ≤ c)
    (hA : Clip g c d A a) (hA' : Clip g c d A' a')
    (hB : Clip g c d B b) (hB' : Clip g c d B' b')
    (hC : Clip g c d C k) (hC' : Clip g c d C' k')
    (heA : ‖weighted g (A-A')‖^2 ≤ d)
    (heB : ‖weighted g (B-B')‖^2 ≤ d)
    (heC : ‖weighted g (C-C')‖^2 ≤ d) :
    ‖residual g A a B b C k - residual g A' a' B' b' C' k'‖ ≤
      12 * Real.sqrt (c*d) := by
  have h1 := one_change hg hc hA hA' hB hC heA
  have h2 : ‖residual g A' a' B b C k - residual g A' a' B' b' C k‖ ≤
      4 * Real.sqrt (c*d) := by
    rw [cycle_diff g hg,cycle_diff g hg]
    exact one_change hg hc hB hB' hC hA' heB
  have h3 : ‖residual g A' a' B' b' C k - residual g A' a' B' b' C' k'‖ ≤
      4 * Real.sqrt (c*d) := by
    rw [cycle_diff g hg]
    exact one_change hg hc hC hC' hA' hB' heC
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at h
  exact h.trans (by linarith)

open scoped Kronecker

omit [DecidableEq I] [Fintype τ] in
theorem weighted_mul (g : τ → ℝ) (P : Matrix I I 𝕜) (A : Matrix I τ 𝕜) :
    weighted g (P*A) = P * weighted g A := by
  ext i t
  simp only [weighted, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] [Fintype τ] [Fintype I] in
theorem weighted_sub (g : τ → ℝ) (A B : Matrix I τ 𝕜) :
    weighted g (A-B) = weighted g A - weighted g B := by
  ext i t
  simp only [weighted, Matrix.of_apply, Matrix.sub_apply,mul_sub]

omit [DecidableEq I] [Fintype τ] in
theorem Subunit.project (hA : Subunit A) (P : Matrix I I 𝕜)
    (hp : Pᴴ=P) (hi : P*P=P) : Subunit (P*A) := by
  intro t
  let V : Matrix I Unit 𝕜 := Matrix.of fun i _ => A i t
  have h := proj_contract P hp hi V
  simp only [rowSquare, Fintype.sum_unique, Matrix.mul_apply, V, Matrix.of_apply] at h
  exact h.trans (hA t)

theorem clip_of_cap (hA : Subunit A) (P : Matrix I I 𝕜) (hp : Pᴴ=P) (hi : P*P=P)
    (hm : ‖P * weighted g A‖^2 ≤ d)
    (h : ((c : 𝕜) • (1 : Matrix I I 𝕜) -
      (1-P) * (weighted g A * (weighted g A)ᴴ) * (1-P)).PosSemidef) :
    Clip g c d A (P*A) := by
  refine ⟨hA,hA.project P hp hi,by rwa [weighted_mul],?_⟩
  have e : A-P*A = (1-P)*A := by rw [Matrix.sub_mul, Matrix.one_mul]
  unfold Cap
  rw [e,weighted_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp,
    ← Matrix.mul_assoc,Matrix.mul_assoc (1-P) (weighted g A)]
  exact h

omit [DecidableEq J] [DecidableEq K] [Fintype τ] in
theorem pair_mul (Q : Matrix J J 𝕜) (R : Matrix K K 𝕜)
    (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) :
    pair (Q*B) (R*C) = (Q ⊗ₖ R) * pair B C := by
  ext ⟨i,j⟩ t
  simp only [pair, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem block_project (g : τ → ℝ) (P : Matrix I I 𝕜) (Q : Matrix J J 𝕜)
    (R : Matrix K K 𝕜) (A : Matrix I τ 𝕜) (B : Matrix J τ 𝕜) (C : Matrix K τ 𝕜) :
    block g (P*A) (Q*B) (R*C) = P * block g A B C * (Q ⊗ₖ R)ᵀ := by
  simp only [block,pair_mul,weighted_mul,transpose_mul,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem contract_residual (P : Matrix I I 𝕜) (Q : Matrix J J 𝕜)
    (hp : Pᴴ=P) (hi : P*P=P) (hq : Qᴴ=Q) (hj : Q*Q=Q) (M : Matrix I J 𝕜) :
    ‖M-P*M*Q‖ ≤ ‖M‖ := by
  have he : (M*(P*M*Q)ᴴ).trace = ((P*M*Q)*(P*M*Q)ᴴ).trace := by
    rw [conjTranspose_mul,conjTranspose_mul,hp,hq]
    calc
      _ = (M * Q * Mᴴ * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (M * Q * Mᴴ) * P).trace := by rw [trace_mul_cycle P (M*Q*Mᴴ) P,hi, trace_mul_comm]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Q,hj]
  have h := rect_diff M (P*M*Q)
  rw [he,rect_trace,RCLike.ofReal_re] at h
  exact le_of_sq_le_sq (by linarith only [h, sq_nonneg ‖P*M*Q‖]) (norm_nonneg _)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem residual_bound (g : τ → ℝ) (P : Matrix I I 𝕜) (Q : Matrix J J 𝕜)
    (R : Matrix K K 𝕜) (hp : Pᴴ=P) (hi : P*P=P) (hq : Qᴴ=Q) (hj : Q*Q=Q)
    (hr : Rᴴ=R) (hk : R*R=R) (A : Matrix I τ 𝕜) (B : Matrix J τ 𝕜)
    (C : Matrix K τ 𝕜) :
    ‖residual g A (P*A) B (Q*B) C (R*C)‖ ≤ ‖block g A B C‖ := by
  rw [residual,block_project]
  refine contract_residual _ _ hp hi ?_ ?_ _
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_kronecker,hq,hr]
  · rw [← transpose_mul, ← mul_kronecker_mul,hj,hk]

/-- The all-high complement of the first frame sum is controlled by the
full norm of the second, plus the telescoping error. -/
theorem low_residual (hg : ∀ t, 0 ≤ g t) (hc : 0 ≤ c)
    (P : Matrix I I 𝕜) (Q : Matrix J J 𝕜) (R : Matrix K K 𝕜)
    (hp : Pᴴ=P) (hi : P*P=P) (hq : Qᴴ=Q) (hj : Q*Q=Q) (hr : Rᴴ=R) (hk : R*R=R)
    (hA : Clip g c d A (P*A)) (hA' : Clip g c d A' (P*A'))
    (hB : Clip g c d B (Q*B)) (hB' : Clip g c d B' (Q*B'))
    (hC : Clip g c d C (R*C)) (hC' : Clip g c d C' (R*C'))
    (heA : ‖weighted g (A-A')‖^2 ≤ d)
    (heB : ‖weighted g (B-B')‖^2 ≤ d)
    (heC : ‖weighted g (C-C')‖^2 ≤ d) :
    ‖residual g A (P*A) B (Q*B) C (R*C)‖ ≤
      ‖block g A' B' C'‖ + 12 * Real.sqrt (c*d) := by
  have ht := telescope hg hc hA hA' hB hB' hC hC' heA heB heC
  have he := residual_bound g P Q R hp hi hq hj hr hk A' B' C'
  have h := (norm_add_le _ _).trans (add_le_add ht he)
  rwa [sub_add_cancel, add_comm (12 * _)] at h

open GrowthSpectral

theorem compressed_energy (X Y U : Matrix I τ 𝕜) (n D : ℝ) (hn : 0 ≤ n)
    (hf : X * Yᴴ = (n : 𝕜) • (1 : Matrix I I 𝕜))
    (hd : ‖X-Y‖^2 ≤ 2*D) (he : ‖X-U‖^2 ≤ 338*D)
    (T P : Matrix I I 𝕜) (ht : Tᴴ=T) (ht' : T*T=T) (hp : Pᴴ=P) (hi : P*P=P)
    (hl : 8*n*RCLike.re P.trace ≤ ‖P*(T*X)‖^2 + ‖P*(T*U)‖^2) :
    ‖P*(T*X)‖^2 + ‖P*(T*U)‖^2 ≤ 2728*D := by
  have hw (V : Matrix I τ 𝕜) : ‖P*(T*V)‖^2 ≤ ‖V‖^2 :=
    (proj_contract P hp hi _).trans (proj_contract T ht ht' _)
  have h1 := (hw (X-Y)).trans hd
  have h2 := (hw (X-U)).trans he
  have h3 := proj_contract T ht ht' P
  rw [← frobenius_norm_conjTranspose (T*P),conjTranspose_mul,hp,ht,
    GrowthSpan.projection_norm_sq P hp hi] at h3
  have h4 : P*(T*X)*(P*(T*Y))ᴴ = (n : 𝕜) • (P*T*(P*T)ᴴ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc P T Y, conjTranspose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P*T) X, hf, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  rw [Matrix.mul_sub,Matrix.mul_sub,rect_diff,h4,trace_smul,smul_eq_mul,
    RCLike.re_ofReal_mul,rect_trace,RCLike.ofReal_re] at h1
  rw [Matrix.mul_sub,Matrix.mul_sub] at h2
  have h := norm_sub_le (P*(T*X)) (P*(T*X)-P*(T*U))
  rw [sub_sub_cancel] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [h1,h2,hs,hl,mul_le_mul_of_nonneg_left h3 hn,
    sq_nonneg ‖P*(T*Y)‖, sq_nonneg (‖P*(T*X)‖ - ‖P*(T*X)-P*(T*U)‖)]

/-- After an arbitrary orthogonal compression T, choose the same high
projection for the original frame and the aligned approximants. -/
theorem exists_clip (g : τ → ℝ) (A B Y : Matrix I τ 𝕜) (n D : ℝ)
    (hn : 0 ≤ n) (hA : Subunit A) (hB : Subunit B)
    (hf : weighted g A * Yᴴ = (n : 𝕜) • (1 : Matrix I I 𝕜))
    (hd : ‖weighted g A-Y‖^2 ≤ 2*D)
    (he : ‖weighted g A-weighted g B‖^2 ≤ 338*D)
    (T : Matrix I I 𝕜) (ht : Tᴴ=T) (ht' : T*T=T) :
    ∃ P : Matrix I I 𝕜, Pᴴ=P ∧ P*P=P ∧
      Clip g (8*n) (2728*D) (T*A) (P*(T*A)) ∧
      Clip g (8*n) (2728*D) (T*B) (P*(T*B)) ∧
      ‖weighted g (T*A - T*B)‖^2 ≤ 2728*D := by
  have hX := posSemidef_self_mul_conjTranspose (T * weighted g A)
  have hU := posSemidef_self_mul_conjTranspose (T * weighted g B)
  have hZ := hX.add hU
  have hp := high_adj hZ (8*n)
  have hi := high_idem hZ (8*n)
  have hl := high_energy hZ (8*n)
  rw [Matrix.mul_add, trace_add, map_add, projectedTrace _ hp hi, projectedTrace _ hp hi] at hl
  have hm := compressed_energy _ _ _ n D hn hf hd he T _ ht ht' hp hi hl
  obtain ⟨hlx,hlu⟩ := splitCap hX (8*n) hU _ (low_adj hZ _)
    (low_cap_one hZ (8*n) (by positivity))
  let P := high hZ (8*n)
  refine ⟨P,hp,hi,clip_of_cap (hA.project T ht ht') P hp hi ?_ ?_,
    clip_of_cap (hB.project T ht ht') P hp hi ?_ ?_,?_⟩
  · rw [weighted_mul]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hm
  · rw [weighted_mul]
    exact hlx
  · rw [weighted_mul]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hm
  · rw [weighted_mul]
    exact hlu
  · rw [weighted_sub,weighted_mul,weighted_mul, ← Matrix.mul_sub]
    refine ((proj_contract T ht ht' _).trans he).trans ?_
    linarith only [hd,sq_nonneg ‖weighted g A-Y‖]

#print axioms rightAction
#print axioms leftAction
#print axioms low_block
#print axioms telescope
#print axioms low_residual
#print axioms exists_clip
end
end GrowthLow
