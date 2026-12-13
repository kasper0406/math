import GrowthAligned
import GrowthQuantitative

/-! Weighted columns for a normalized matrix multiplication decomposition.
Contracting the unused wire of the coefficient identity gives a dual frame
identity. The trace deficit bounds two Frobenius errors for the entire frame. -/
namespace GrowthFrame
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def X (g : τ → ℝ) (A : τ → Matrix ι ι 𝕜) : Matrix (ι × ι) τ 𝕜 :=
  Matrix.of fun ij t => (Real.sqrt (g t) : 𝕜) * A t ij.1 ij.2

abbrev X0 (g : τ → ℝ) (a : τ → Matrix ι ι 𝕜) := X g a

def Y (g : τ → ℝ) (B C : τ → Matrix ι ι 𝕜) : Matrix (ι × ι) τ 𝕜 :=
  X g fun t => (B t * C t)ᴴ

/-- Contract the final common index of the exact coefficient identity. -/
theorem frame (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) :
    X g A * (Y g B C)ᴴ = (Fintype.card ι : 𝕜) • 1 := by
  ext ⟨i,j⟩ ⟨l,m⟩
  have he (k : ι) := congrArg (fun M => M (i,m,k) (l,j,k)) hid
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, term_apply] at he
  calc
    _ = ∑ t, (g t : 𝕜) * (A t i j * (B t * C t) m l) := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun t _ => ?_
      simp only [X,Y,Matrix.of_apply,conjTranspose_apply,star_mul,star_star]
      rw [RCLike.star_def,RCLike.conj_ofReal]
      have h : (Real.sqrt (g t) : 𝕜)^2 = g t := by
        rw [← RCLike.ofReal_pow, Real.sq_sqrt (hg _)]
      linear_combination A t i j * (B t * C t) m l * h
    _ = ∑ k : ι, (1 : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜) (i,m,k) (l,j,k) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => he k
    _ = _ := by
      simp [Matrix.one_apply, Matrix.smul_apply, eq_comm (a := m) (b := j)]

theorem projectFrame (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
    (P : Matrix (ι × ι) (ι × ι) 𝕜) (hp : Pᴴ = P) (hi : P * P = P) :
    (P * X g A) * (P * Y g B C)ᴴ = (Fintype.card ι : 𝕜) • P := by
  rw [conjTranspose_mul, hp, Matrix.mul_assoc, ← Matrix.mul_assoc (X g A),
    frame A B C g hg hid,Matrix.smul_mul,Matrix.one_mul, Matrix.mul_smul, hi]

theorem normDiff (A a : τ → Matrix ι ι 𝕜) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    ‖X g A - X g a‖^2 = ∑ t, g t * ‖A t - a t‖^2 := by
  rw [GrowthAlignment.rowSquare, Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [GrowthAlignment.rowSquare, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [X, Matrix.of_apply, Matrix.sub_apply, ← mul_sub, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hg t)]

theorem sumDeficit (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) :
    ∑ t, g t * (1 - RCLike.re (A t * (B t * C t)).trace) =
      (∑ t, g t) - (Fintype.card ι : ℝ)^3 := by
  have e := congrArg (fun M => RCLike.re (Matrix.trace M)) hid
  simp only [trace_sum, trace_smul, smul_eq_mul, term_trace, map_sum,
    RCLike.re_ofReal_mul, trace_one, RCLike.natCast_re] at e
  simp only [mul_sub, mul_one, sum_sub_distrib, e, Fintype.card_prod, Nat.cast_mul]
  ring

theorem errorFrame (A B C a : τ → Matrix ι ι 𝕜) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) (c : ℝ)
    (h : ∀ t, ‖A t - a t‖^2 ≤ c * (1 - RCLike.re (A t * (B t * C t)).trace)) :
    ‖X g A - X g a‖^2 ≤ c * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  rw [normDiff A a g hg, ← sumDeficit A B C g hid, Finset.mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h t) (hg _)

theorem defectFrame (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) :
    ‖X g A - Y g B C‖^2 ≤ 2 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) :=
  errorFrame A B C (fun t => (B t*C t)ᴴ) g hg hid 2 fun t =>
    GrowthExact.defect _ _ _ (ha t) (hb t) (hc t)

theorem approxFrame (A B C a : τ → Matrix ι ι 𝕜) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
    (h : ∀ t, ‖A t - a t‖^2 ≤ 338 * (1 - RCLike.re (A t * (B t * C t)).trace)) :
    ‖X g A - X0 g a‖^2 ≤ 338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) :=
  errorFrame A B C a g hg hid 338 h

omit [Fintype ι] in
theorem cycleId (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) :
    ∑ t, (g t : 𝕜) • term (B t) (C t) (A t) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  have he := congrArg (fun M => M (k,i,j) (n,l,m)) hid
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, term_apply] at he ⊢
  calc
    _ = ∑ t, (g t : 𝕜) * (A t k l * (B t i m * C t j n)) := by
      exact sum_congr rfl fun t _ => by ring
    _ = _ := he.trans (by simp [Matrix.one_apply,and_comm,and_assoc])

/-- A common set of three families of unit rows simultaneously witnesses the
three global frame errors. The rows are shared between adjacent factors. -/
theorem alignedFrames (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1) :
    ∃ u v w : τ → Matrix Unit ι 𝕜,
      (∀ t, ‖u t‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧ (∀ t, ‖w t‖ = 1) ∧
      ‖X g A - X0 g (fun t => (u t)ᴴ * v t)‖^2 ≤
        338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) ∧
      ‖X g B - X0 g (fun t => (v t)ᴴ * w t)‖^2 ≤
        338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) ∧
      ‖X g C - X0 g (fun t => (w t)ᴴ * u t)‖^2 ≤
        338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  choose u v w hu hv hw hA hB hC using fun t =>
    GrowthAligned.approximants _ _ _ (ha t) (hb t) (hc t)
  have hid' := cycleId A B C g hid
  have hid'' := cycleId B C A g hid'
  refine ⟨u,v,w,hu,hv,hw,approxFrame A B C _ g hg hid hA,
    approxFrame B C A _ g hg hid' ?_,approxFrame C A B _ g hg hid'' ?_⟩
  · intro t
    rw [trace_mul_cycle']
    exact hB t
  · intro t
    rw [trace_mul_cycle',trace_mul_cycle']
    exact hC t

#print axioms frame
#print axioms projectFrame
#print axioms defectFrame
#print axioms approxFrame
#print axioms cycleId
#print axioms alignedFrames
end
end GrowthFrame
