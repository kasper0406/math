import GrowthDual

/-! Mapping an arbitrary exact real or complex matrix multiplication
decomposition to a dictionary certificate. Zero summands yield zero
columns and do not require a separate index type. -/
namespace GrowthDual
open Matrix Finset GrowthFrame GrowthExact GrowthCut
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

private theorem abs_tri (A B C : Matrix ι ι 𝕜) :
    ‖(term A B C).trace‖ ≤ growth A B C := by
  let z := (A*(B*C)).trace
  have h := GrowthCut.tri (star z • A) B C
  rw [term_trace, Matrix.smul_mul, trace_smul, smul_eq_mul, norm_smul, norm_star] at h
  change RCLike.re (star z * z) ≤ _ at h
  rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re] at h
  rw [term_trace]
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with he | hp
  · rw [← he]
    unfold growth
    positivity
  apply le_of_mul_le_mul_left _ hp
  unfold growth
  linarith only [h]

def atom (A B C : Matrix ι ι 𝕜) :=
  ((growth A B C : 𝕜)⁻¹) • term A B C

theorem atom_scale (A B C : Matrix ι ι 𝕜) :
    (growth A B C : 𝕜) • atom A B C = term A B C := by
  by_cases hg : growth A B C = 0
  · have ht : term A B C = 0 := norm_eq_zero.mp ((term_norm A B C).trans hg)
    rw [atom,ht,smul_zero,smul_zero]
  · rw [atom,smul_smul,mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hg),one_smul]

theorem atom_trace (A B C : Matrix ι ι 𝕜) :
    ‖(atom A B C).trace‖ ≤ 1 := by
  have hg : 0 ≤ growth A B C := by unfold growth; positivity
  rw [atom, trace_smul,smul_eq_mul,norm_mul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg hg]
  rcases hg.eq_or_lt with h | h
  · rw [← h, _root_.inv_zero,zero_mul]
    exact zero_le_one
  · rw [inv_mul_le_iff₀ h,mul_one]
    exact abs_tri A B C

abbrev Coord (ι : Type*) := (ι × ι × ι) × (ι × ι × ι)

def target (ι : Type*) [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Coord ι) Unit 𝕜 :=
  Matrix.of fun z _ => (1 : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜) z.1 z.2

theorem target_norm :
    ‖target ι 𝕜‖^2 = (Fintype.card ι : ℝ)^3 := by
  let M := (1 : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
  have he : ‖target ι 𝕜‖^2 = ‖M‖^2 := by
    simp only [GrowthAlignment.rowSquare,Coord,target,M, Matrix.of_apply,
      Fintype.sum_unique, Fintype.sum_prod_type]
  rw [he,GrowthSpan.projection_norm_sq M conjTranspose_one (Matrix.one_mul _)]
  rw [show M = 1 from rfl,trace_one,RCLike.natCast_re]
  simp only [Fintype.card_prod,Nat.cast_mul]
  ring

variable (A B C : τ → Matrix ι ι 𝕜)

def weights (t : τ) := growth (A t) (B t) (C t)

def dictionary : Matrix (Coord ι) τ 𝕜 :=
  Matrix.of fun z t => atom (A t) (B t) (C t) z.1 z.2

def response := (dictionary A B C)ᴴ * target ι 𝕜

def gram := (dictionary A B C)ᴴ * dictionary A B C

omit [Fintype τ] in
theorem response_apply (t : τ) :
    response A B C t () = star (atom (A t) (B t) (C t)).trace := by
  rw [response, Matrix.mul_apply]
  change (∑ z : (ι × ι × ι) × (ι × ι × ι), _) = _
  rw [Fintype.sum_prod_type]
  simp [dictionary,target,Matrix.one_apply,mul_ite,Matrix.trace]

omit [Fintype τ] in
theorem response_le (t : τ) : ‖response A B C t ()‖ ≤ 1 := by
  rw [response_apply,norm_star]
  exact atom_trace _ _ _

omit [Fintype τ] in
theorem weights_nonneg (t : τ) : 0 ≤ weights A B C t := by
  unfold weights growth
  positivity

theorem represent (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    dictionary A B C * coeff 𝕜 (weights A B C) = target ι 𝕜 := by
  ext ⟨i,j⟩ u
  have he := congrArg (fun M => M i j) hid
  simp only [Matrix.sum_apply] at he
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun t _ => ?_
  simpa only [dictionary,Matrix.of_apply,coeff,weights,Matrix.smul_apply,smul_eq_mul,mul_comm]
    using congrArg (fun M => M i j) (atom_scale (A t) (B t) (C t))

theorem cost :
    oneNorm (coeff 𝕜 (weights A B C)) = ∑ t,‖A t‖ * ‖B t‖ * ‖C t‖ := by
  refine sum_congr rfl fun t _ => ?_
  rw [coeff,Matrix.of_apply,RCLike.norm_ofReal,abs_of_nonneg (weights_nonneg A B C t)]
  rfl

theorem dual_exact (hid : ∑ t, term (A t) (B t) (C t) = 1) (y : Matrix τ Unit 𝕜) :
    (Fintype.card ι : ℝ)^3 - oneNorm y ≤ (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) *
      peak (response A B C - gram A B C * y) := by
  have he := certificate _ _ _ (represent A B C hid) (response_le A B C) y
  rw [target_norm,cost] at he
  exact he

theorem dual_exact_signed (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (y : Matrix τ Unit 𝕜) (m : ℝ)
    (hm : ∀ t, RCLike.re ((response A B C - gram A B C * y) t ()) ≤ m) :
    (Fintype.card ι : ℝ)^3 - oneNorm y ≤ (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) * m := by
  have he := signed_certificate _ _ _ (weights_nonneg A B C) (represent A B C hid)
    (response_le A B C) y m hm
  rw [target_norm] at he
  exact he

variable [DecidableEq τ]

/-- The Gram projection on eigenvalues at most s, applied to the
correlations of the normalized summands with matrix multiplication. -/
def filtered (s : ℝ) := small (dictionary A B C) s * response A B C

theorem spectral_exact (hid : ∑ t, term (A t) (B t) (C t) = 1) (s : ℝ) (hs : 0 < s) :
    (Fintype.card ι : ℝ)^3 - Fintype.card τ / s ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) * peak (filtered A B C s) := by
  have he := spectral _ _ _ (represent A B C hid) (response_le A B C) s hs
  rw [target_norm,cost] at he
  exact he

theorem spectral_exact_signed (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (s : ℝ) (hs : 0 < s) (m : ℝ) (hm : ∀ t, RCLike.re (filtered A B C s t ()) ≤ m) :
    (Fintype.card ι : ℝ)^3 - Fintype.card τ / s ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) * m := by
  have he := signed_spectral _ _ _ (weights_nonneg A B C) (represent A B C hid)
    (response_le A B C) s hs m hm
  rw [target_norm] at he
  exact he

theorem discarded_exact (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (s : ℝ) (hs : 0 < s) :
    let w := coeff 𝕜 (weights A B C)
    let X := dictionary A B C
    let P := small X s
    oneNorm (w - P*w) ≤ Fintype.card τ / s ∧
      ‖target ι 𝕜 - X*(P*w)‖^2 ≤ Fintype.card τ / s :=
  (discarded _ _ _ (represent A B C hid) (response_le A B C) s hs).imp_right And.left

/-- A sufficient condition for a multiplicative penalty of L/2.
Taking L to be a positive power of n requires a new bound on the
filtered response, which is an explicit hypothesis here. -/
theorem penalty_if (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R L : ℝ) (hR : (Fintype.card τ : ℝ) ≤ R) (hr : 0 < R) (hl : 0 < L)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hm : ∀ t, RCLike.re (filtered A B C (2*R/(Fintype.card ι : ℝ)^3) t ()) ≤ 1/L) :
    (Fintype.card ι : ℝ)^3 * L ≤ 2 * ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  let s := 2*R/(Fintype.card ι : ℝ)^3
  have hs : 0 < s := by unfold s; positivity
  have he := spectral_exact_signed A B C hid s hs (1/L) hm
  have hh : (Fintype.card τ : ℝ) / s ≤ (Fintype.card ι : ℝ)^3 / 2 := by
    refine (div_le_div_of_nonneg_right hR hs.le).trans_eq ?_
    unfold s
    rw [div_div_eq_mul_div]
    field_simp
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hl] at he
  linarith only [he,mul_le_mul_of_nonneg_right hh hl.le]

#print axioms represent
#print axioms dual_exact
#print axioms dual_exact_signed
#print axioms spectral_exact
#print axioms spectral_exact_signed
#print axioms discarded_exact
#print axioms penalty_if
end
end GrowthDual
