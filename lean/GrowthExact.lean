import GrowthRank
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GrowthExact
open Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- The coefficient rearrangement for a single product in cyclic order. -/
def term (A B C : Matrix ι ι 𝕜) : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜 :=
  (A ⊗ₖ (B ⊗ₖ C)).submatrix id (fun x => (x.2.1, x.2.2, x.1))

omit [Fintype ι] [DecidableEq ι] in
theorem term_apply (A B C : Matrix ι ι 𝕜) (i j k l m n : ι) :
    term A B C (i,j,k) (l,m,n) = A i m * (B j n * C k l) := by
  rfl

omit [DecidableEq ι] in
theorem term_trace (A B C : Matrix ι ι 𝕜) :
    (term A B C).trace = (A * (B * C)).trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, term_apply, Matrix.mul_apply,
    Finset.mul_sum]

omit [DecidableEq ι] in
theorem term_act (P Q R A B C : Matrix ι ι 𝕜) :
    (P ⊗ₖ (Q ⊗ₖ R)) * term A B C = term (P * A) (Q * B) (R * C) := by
  unfold term
  rw [mul_kronecker_mul, mul_kronecker_mul]
  exact submatrix_mul_equiv (P ⊗ₖ (Q ⊗ₖ R)) (A ⊗ₖ (B ⊗ₖ C)) id
    (Equiv.refl _) (fun x : ι × ι × ι => (x.2.1,x.2.2,x.1))

theorem square_trace (A : Matrix ι ι 𝕜) :
    (A * Aᴴ).trace = ((‖A‖^2 : ℝ) : 𝕜) := by
  have hn : ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [hn]
  simp [Matrix.trace, Matrix.mul_apply, RCLike.star_def, RCLike.mul_conj]

theorem defect (A B C : Matrix ι ι 𝕜) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1) :
    ‖A - (B*C)ᴴ‖^2 ≤ 2 * (1 - RCLike.re (A * (B * C)).trace) := by
  have h := Matrix.frobenius_norm_mul B C
  rw [hb,hc,one_mul] at h
  have hh : ‖B*C‖^2 ≤ 1 := by nlinarith [norm_nonneg (B*C)]
  have he := congrArg RCLike.re (square_trace (A - (B*C)ᴴ))
  rw [conjTranspose_sub, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, square_trace, ha,
    ← conjTranspose_mul, trace_conjTranspose, trace_mul_comm (B*C)ᴴ, square_trace] at he
  simp [RCLike.star_def] at he
  rw [conjTranspose_mul]
  linarith

omit [DecidableEq ι] in
theorem regular (A B C : Matrix ι ι 𝕜)
    (ha : A = (B*C)ᴴ) (hb : B = (C*A)ᴴ) (hc : C = (A*B)ᴴ) :
    A * Aᴴ * A = A := by
  have h1 : A = Cᴴ * Bᴴ := ha.trans (conjTranspose_mul B C)
  have h2 : Bᴴ = C * A := by rw [hb, conjTranspose_conjTranspose]
  have h3 : Bᴴ * Aᴴ = C := (conjTranspose_mul A B).symm.trans hc.symm
  calc
    _ = Cᴴ * (Bᴴ * Aᴴ) * A := by rw [← Matrix.mul_assoc Cᴴ, ← h1]
    _ = A := by rw [h3,Matrix.mul_assoc,← h2,← h1]

theorem per_term (A B C : Matrix ι ι 𝕜)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1)
    (ht : RCLike.re (A * (B * C)).trace = 1) :
    A = (B*C)ᴴ := by
  have h := defect A B C ha hb hc
  rw [ht, sub_self, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

def support (A B C : Matrix ι ι 𝕜) :=
  (A * Aᴴ) ⊗ₖ ((B * Bᴴ) ⊗ₖ (C * Cᴴ))

theorem support_fix (A B C : Matrix ι ι 𝕜)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1)
    (ht : RCLike.re (A * (B * C)).trace = 1) :
    support A B C * term A B C = term A B C ∧
    support A B C * support A B C = support A B C ∧
    (support A B C).trace = 1 := by
  have ea := per_term A B C ha hb hc ht
  rw [trace_mul_cycle'] at ht
  have ec := per_term C A B hc ha hb ht
  rw [trace_mul_cycle'] at ht
  have eb := per_term B C A hb hc ha ht
  have fa := regular A B C ea eb ec
  have fb := regular B C A eb ec ea
  have fc := regular C A B ec ea eb
  unfold support
  refine ⟨?_, ?_, ?_⟩
  · rw [term_act, fa, fb, fc]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc,
       ← Matrix.mul_assoc (B * Bᴴ), ← Matrix.mul_assoc (C * Cᴴ), fa, fb, fc]
  · rw [trace_kronecker, trace_kronecker, square_trace, square_trace, square_trace,
       ha, hb, hc]
    simp

theorem floor_count (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 < g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
    (hcost : ∑ t, g t ≤ (Fintype.card ι : ℝ)^3) :
    Fintype.card ι ^ 3 ≤ Fintype.card τ := by
  let v t := RCLike.re (A t * (B t * C t)).trace
  have hu (t : τ) : 0 ≤ g t * (1 - v t) := by
    refine mul_nonneg (hg t).le ?_
    have h := defect _ _ _ (ha t) (hb t) (hc t)
    unfold v
    linarith [sq_nonneg ‖A t - (B t * C t)ᴴ‖]
  have hs : ∑ t, g t * v t = (Fintype.card ι : ℝ)^3 := by
    have e := congrArg (fun M => RCLike.re (Matrix.trace M)) hid
    simp only [trace_sum, trace_smul, smul_eq_mul, term_trace, map_sum,
      RCLike.re_ofReal_mul, trace_one, RCLike.natCast_re] at e
    unfold v
    rw [e, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    ring
  have hzero : ∑ t, g t * (1 - v t) ≤ 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
    exact sub_nonpos.mpr hcost
  have ht (t : τ) : v t = 1 := by
    have h := (single_le_sum (s := univ) (fun i _ => hu i) (mem_univ t)).trans hzero
    have he := le_antisymm h (hu t)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hg t).ne')).symm
  have hh (t : τ) := support_fix _ _ _ (ha t) (hb t) (hc t) (ht t)
  have he := GrowthRank.count (fun t => support (A t) (B t) (C t)) _ hid
    (fun t => by rw [Matrix.mul_smul, (hh t).1])
    (fun t => (hh t).2.1) (fun t => (hh t).2.2)
  simpa only [Fintype.card_prod, pow_succ, pow_zero, one_mul, Nat.mul_assoc] using he


def unitFactor (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := ((‖A‖ : 𝕜)⁻¹) • A

theorem unit_norm (A : Matrix ι ι 𝕜) (h : A ≠ 0) : ‖unitFactor A‖ = 1 := by
  rw [unitFactor, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

def growth (A B C : Matrix ι ι 𝕜) := ‖A‖ * ‖B‖ * ‖C‖

theorem rescale (A B C : Matrix ι ι 𝕜) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    (growth A B C : 𝕜) • term (unitFactor A) (unitFactor B) (unitFactor C) = term A B C := by
  have en (U : Matrix ι ι 𝕜) (h : U ≠ 0) : (‖U‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [Matrix.smul_apply, term_apply, unitFactor, smul_eq_mul, growth, RCLike.ofReal_mul]
  calc
    _ = ((‖A‖ : 𝕜) * (‖A‖ : 𝕜)⁻¹) * ((‖B‖ : 𝕜) * (‖B‖ : 𝕜)⁻¹) *
        ((‖C‖ : 𝕜) * (‖C‖ : 𝕜)⁻¹) * (A i m * (B j n * C k l)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (en A ha), mul_inv_cancel₀ (en B hb),
                  mul_inv_cancel₀ (en C hc), one_mul, one_mul, one_mul]

theorem strict_of_nonzero (A B C : τ → Matrix ι ι 𝕜)
    (hne : ∀ t, A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : Fintype.card τ < Fintype.card ι ^ 3) :
    (Fintype.card ι : ℝ)^3 < ∑ t, growth (A t) (B t) (C t) := by
  by_contra! h
  apply hr.not_ge
  refine floor_count (unitFactor ∘ A) (unitFactor ∘ B) (unitFactor ∘ C)
    (fun t => growth (A t) (B t) (C t)) ?_ (fun t => unit_norm _ (hne t).1)
    (fun t => unit_norm _ (hne t).2.1) (fun t => unit_norm _ (hne t).2.2) ?_ h
  · intro t
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hne t).1) (norm_pos_iff.mpr (hne t).2.1))
      (norm_pos_iff.mpr (hne t).2.2)
  · refine Eq.trans (sum_congr rfl fun t _ => ?_) hid
    exact rescale _ _ _ (hne t).1 (hne t).2.1 (hne t).2.2


private theorem sum_active (p : τ → Prop) [DecidablePred p] {E : Type*} [AddCommMonoid E] (f : τ → E)
      (hf : ∀ t, ¬p t → f t = 0) : ∑ t : Subtype p, f t = ∑ t, f t := by
  have e := Fintype.sum_subtype_add_sum_subtype p f
  rwa [sum_eq_zero (s := univ) (f := fun t : {x // ¬p x} => f t)
      (fun t _ => hf t t.property),add_zero] at e

theorem dropZeros (A B C : τ → Matrix ι ι 𝕜)
    [DecidablePred fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0] :
    let p t := A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
    (∑ t : Subtype p, term (A t) (B t) (C t)) = ∑ t, term (A t) (B t) (C t) ∧
    (∑ t : Subtype p, ‖A t‖ * ‖B t‖ * ‖C t‖) = ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  let p := fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
  have ht := sum_active p (fun t => term (A t) (B t) (C t)) (by
    intro t h
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    by_cases ha : A t = 0
    · simp [term_apply,ha]
    by_cases hb : B t = 0
    · simp [term_apply,hb]
    have hc : C t = 0 := Classical.byContradiction fun hc => h ⟨ha,hb,hc⟩
    simp [term_apply,hc])
  have hg := sum_active p (fun t => ‖A t‖ * ‖B t‖ * ‖C t‖) (by
    intro t h
    by_cases ha : A t = 0
    · simp [ha]
    by_cases hb : B t = 0
    · simp [hb]
    have hc : C t = 0 := Classical.byContradiction fun hc => h ⟨ha,hb,hc⟩
    simp [hc])
  exact ⟨ht,hg⟩

/-- Any exact bilinear multiplication formula using fewer than n³ terms
strictly exceeds classical Euclidean coefficient growth. The factors
can have arbitrary scales and zero summands are allowed. -/
theorem strict (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : Fintype.card τ < Fintype.card ι ^ 3) :
    (Fintype.card ι : ℝ)^3 < ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  classical
  let p := fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
  obtain ⟨ht,hg⟩ := dropZeros A B C
  rw [← hg]
  exact strict_of_nonzero (fun t : Subtype p => A t) (fun t => B t) (fun t => C t)
    (fun t => t.property) (ht.trans hid) (lt_of_le_of_lt (Fintype.card_subtype_le p) hr)

/-- The contracted identity uses all the matching-wire equations,
including zeros. The second frame has columns vec((B_t C_t)ᴴ). -/
theorem contract (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Matrix.of fun (x : ι × ι) t => A t x.1 x.2) *
    (Matrix.of fun (y : ι × ι) t => ((B t * C t)ᴴ) y.1 y.2)ᴴ =
      (Fintype.card ι : 𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, star_star, Finset.mul_sum]
  rw [sum_comm]
  have h (k : ι) := congrArg (fun M => M (i,m,k) (l,j,k)) hid
  simp only [Matrix.sum_apply, term_apply, Matrix.one_apply, Prod.mk.injEq, and_true] at h
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases e : j = m
  · simp [e]
  · simp [e,Ne.symm e]

#print axioms defect
#print axioms support_fix
#print axioms floor_count
#print axioms strict
#print axioms contract
end
end GrowthExact
