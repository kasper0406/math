import GrowthAlignment
import GrowthSpan
import GrowthSum
import GrowthCut
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A quantitative lower bound from the full coefficient identity.
The only hypotheses of quantitative are the coefficient matrices and
their exact identity. Zero terms are allowed. -/
namespace GrowthQuantitative
open GrowthExact GrowthCut GrowthAlignment GrowthSpan Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def Bound (n R G : ℝ) : Prop :=
  n^3 ≤ G ∧ n^3 - R ≤ 3 * Real.sqrt (2*n*G*(G-n^3)) + (6+Real.sqrt (12*R))*(G-n^3)

def Estimate (n R G : ℝ) (Y : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜) : Prop :=
  let S := RCLike.re Y.trace
  S ≤ G ∧ S - R - Real.sqrt R * ‖Y - 1‖ ≤
    3 * Real.sqrt (2*n*G*(G-S)) + (6+Real.sqrt (12*R))*(G-S)

theorem normalized (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1)
    (Y : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
    (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = Y)
    (r : ℝ) (hr : (Fintype.card τ : ℝ) ≤ r) :
    Estimate (Fintype.card ι) r (∑ t, g t) Y := by
  let v t := RCLike.re (A t * (B t * C t)).trace
  have hv (t : τ) : v t ≤ 1 := by
    have e := tri (A t) (B t) (C t)
    rwa [term_trace,ha,hb,hc,one_mul,one_mul] at e
  have hs : ∑ t, g t * v t = RCLike.re Y.trace := by
    have e := congrArg (fun M => RCLike.re (Matrix.trace M)) hid
    simp only [trace_sum, trace_smul, smul_eq_mul, term_trace, map_sum,
      RCLike.re_ofReal_mul] at e
    exact e
  unfold Estimate
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← hs]
    exact sum_le_sum fun t _ => mul_le_of_le_one_right (hg _) (hv t)
  choose P hP using fun t => alignment _ _ _ (ha t) (hb t) (hc t)
  choose Q hQ using fun t => alignment _ _ _ (hb t) (hc t) (ha t)
  choose R hR using fun t => alignment _ _ _ (hc t) (ha t) (hb t)
  let W := fun t => P t ⊗ₖ (Q t ⊗ₖ R t)
  have he (t : τ) := axes (P t) (Q t) (R t) (hP t).1 (hQ t).1 (hR t).1
      (hP t).2.1 (hQ t).2.1 (hR t).2.1
  obtain ⟨H,hadj,hi,hfix,htr⟩ := projection W (fun t => (he t).2.1)
    (fun t => by
      unfold W
      rw [(he t).2.2,(hP t).2.2.1,(hQ t).2.2.1,(hR t).2.2.1,one_mul,one_mul])
  let u := fun t => RCLike.re ((1-H) * term (A t) (B t) (C t)).trace
  refine GrowthSum.aggregate _ _ _ _ g v u (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hr)
    hg hv hs ?_ ?_
  · have e := congrArg (fun M => RCLike.re (Matrix.trace ((1-H)*M))) hid
    simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, map_sum,
      RCLike.re_ofReal_mul] at e
    unfold u
    rw [e,Matrix.sub_mul, Matrix.one_mul,trace_sub,map_sub]
    have hn := Real.le_sqrt_of_sq_le ((projection_norm_sq H hadj hi).trans_le (htr.trans hr))
    have hb' := (GrowthCut.trace_bound H (Y-1)).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub,map_sub] at hb'
    linarith only [htr,hr,hb']
  · intro t
    have e : ‖H‖^2 ≤ r := (projection_norm_sq H hadj hi).trans_le (htr.trans hr)
    refine estimate H (P t) (Q t) (R t) (A t) (B t) (C t) r (1 - v t)
      hadj hi e (hfix t) (hP t) ?_ ?_ (ha t).le (hb t).le (hc t).le
    · unfold v
      rw [trace_mul_cycle',trace_mul_cycle']
      exact hQ t
    · unfold v
      rw [trace_mul_cycle']
      exact hR t

/-- No exactness is required. The projection argument also controls
the tradeoff between growth, the real trace, and coefficient error. -/
theorem approximate (A B C : τ → Matrix ι ι 𝕜)
    (Y : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = Y) :
    Estimate (Fintype.card ι) (Fintype.card τ) (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) Y := by
  classical
  let p := fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
  obtain ⟨ht,hg⟩ := dropZeros A B C
  rw [← hg]
  refine normalized (fun t : Subtype p => unitFactor (A t))
    (fun t => unitFactor (B t)) (fun t => unitFactor (C t))
    (fun t => growth (A t) (B t) (C t)) ?_ (fun t => unit_norm _ t.property.1)
    (fun t => unit_norm _ t.property.2.1) (fun t => unit_norm _ t.property.2.2) Y ?_ _
    (Nat.cast_le.mpr (Fintype.card_subtype_le p))
  · intro t
    unfold growth
    positivity
  · exact Eq.trans (sum_congr rfl fun t _ => rescale _ _ _ t.property.1 t.property.2.1
      t.property.2.2) (ht.trans hid)

/-- For exact real or complex matrix multiplication, the growth Γ and
deficit D = Γ - n³ satisfy D ≥ 0 and
n³ - R ≤ 3 √(2 n Γ D) + (6 + √(12R)) D. -/
theorem quantitative (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    Bound (Fintype.card ι) (Fintype.card τ) (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) := by
  have h := approximate A B C 1 hid
  have he : RCLike.re (1 : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜).trace =
      (Fintype.card ι : ℝ)^3 := by
    rw [trace_one,RCLike.natCast_re,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    ring
  simpa only [Bound,Estimate,he,sub_self,norm_zero,mul_zero,sub_zero] using h

/-- The two-frame identity already forces the flattening lower bound. -/
theorem budget (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    Fintype.card ι ^ 2 ≤ Fintype.card τ := by
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  have hn' : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he := congrArg (fun M => (Fintype.card ι : 𝕜)⁻¹ • M) (GrowthExact.contract A B C hid)
  rw [← Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hn',one_smul] at he
  have h := rank_mul_le_left ((Fintype.card ι : 𝕜)⁻¹ •
      (Matrix.of fun (x : ι × ι) t => A t x.1 x.2))
    (Matrix.of fun (y : ι × ι) t => ((B t * C t)ᴴ) y.1 y.2)ᴴ
  rw [he,rank_one,Fintype.card_prod] at h
  rw [sq]
  exact h.trans (rank_le_card_width _)

/-- In the range n² ≤ R ≤ n³/2 the additive penalty is at least
n³/(256 √R). This does not imply a polynomial ratio. -/
theorem penalty (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 1 ≤ Fintype.card ι)
    (hsmall : 2 * Fintype.card τ ≤ Fintype.card ι ^ 3) :
    (Fintype.card ι : ℝ)^3 + (Fintype.card ι : ℝ)^3 / (256 * Real.sqrt (Fintype.card τ))
      ≤ ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  have hr := budget A B C hid
  obtain ⟨hg,h⟩ := quantitative A B C hid
  apply (le_sub_iff_add_le').mp
  refine GrowthSum.penalty _ _ _ _ (by exact_mod_cast hn) (by exact_mod_cast hr) rfl ?_ hg h
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm]
  exact_mod_cast hsmall

#print axioms normalized
#print axioms approximate
#print axioms quantitative
#print axioms budget
#print axioms penalty
end
end GrowthQuantitative
