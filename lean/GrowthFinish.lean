import GrowthQuantitative

/-! Reduction from arbitrary real and complex coefficients to the
normalized overlap estimate. Zero summands may be discarded, with the
original rank budget preserved. -/
namespace GrowthFinish
open Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
universe u v

/-- Only normalized complex instances with small positive excess require
the analytic overlap estimate. The budget R may count discarded terms. -/
def Good (ι : Type u) (τ : Type v) [Fintype ι] [DecidableEq ι] [Fintype τ] : Prop :=
  ∀ (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ)
    (_hg : ∀ t, 0 ≤ g t) (_ha : ∀ t, ‖A t‖ = 1) (_hb : ∀ t, ‖B t‖ = 1)
    (_hc : ∀ t, ‖C t‖ = 1)
    (_hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)
    (R : ℝ) (_hr : (Fintype.card τ : ℝ) ≤ R)
    (_hn : 0 < (Fintype.card ι : ℝ))
    (_hd : 0 < (∑ t,g t) - (Fintype.card ι : ℝ)^3)
    (_hsmall : (∑ t,g t) - (Fintype.card ι : ℝ)^3 ≤ (Fintype.card ι : ℝ)^3/65536),
    ∃ H : ℝ, 0 ≤ H ∧ (Fintype.card ι : ℝ)^3 ≤ 2 * Real.sqrt R * H ∧
      H^2 ≤ H * (Real.sqrt ((Fintype.card ι : ℝ)^3) +
        1800 * Real.sqrt (Fintype.card ι * ((∑ t,g t) - (Fintype.card ι : ℝ)^3))) +
        (800000 * (Fintype.card ι * ((∑ t,g t) - (Fintype.card ι : ℝ)^3)) +
          500000000000 * (Real.sqrt (((∑ t,g t) - (Fintype.card ι : ℝ)^3)^5) /
        Real.sqrt ((Fintype.card ι : ℝ)^5)))

/-- Either a linear penalty in the inverse budget, or the branch
created by controlling the two mixed covariance energies. -/
def EitherBound (n R D : ℝ) : Prop :=
  n^5 ≤ 64640000 * R * D ∨ n^17 ≤ 8000000000000^2 * R^2 * D^5

private theorem large {n R D : ℝ} (hn : 1 ≤ n) (hr : n^2 ≤ R)
    (hd : n^3/65536 ≤ D) : EitherBound n R D := by
  have hn' : 0 < n := by linarith
  have hD : 0 ≤ D := le_trans (by positivity) hd
  left
  calc
    n^5 = n^2 * n^3 := by ring
    _ ≤ R * (64640000*D) :=
      mul_le_mul hr (by linarith only [hd,hD]) (by positivity) ((sq_nonneg _).trans hr)
    _ = _ := by ring

open Real in
theorem branches {n R D H : ℝ} (hn : 0 < n) (hr : 0 < R) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hsmall : 64*R ≤ n^3) (hrank : n^3 ≤ 2*√R*H)
    (hoverlap : H^2 ≤ H*(√(n^3) + 1800*√(n*D)) +
      (800000*(n*D) + 500000000000 * (√(D^5)/√(n^5)))) : EitherBound n R D := by
  have he : n^6 ≤ 4 * R * H^2 := by
    have hu := pow_le_pow_left₀ (by positivity) hrank 2
    rw [mul_pow,mul_pow, sq_sqrt hr.le] at hu
    linarith only [hu]
  have hf : 16 * n^3 ≤ H^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
    linarith only [he, mul_le_mul_of_nonneg_right hsmall (sq_nonneg H)]
  have hg : 4 * √(n^3) ≤ H := by
    apply le_of_sq_le_sq _ hh
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [hf]
  let a := 4040000*(n*D)
  let b := 500000000000*(√(D^5)/√(n^5))
  have hx : H^2 ≤ 2*(a+b) := by
    unfold a b
    linarith only [hoverlap, mul_le_mul_of_nonneg_left hg hh,
      sq_nonneg (H/2 - 1800 * √(n*D)), sq_sqrt (show 0 ≤ n*D by positivity)]
  rcases le_total b a with h | h
  · left
    apply le_of_mul_le_mul_left _ hn
    have hu : H^2 ≤ 4*a := by linarith only [hx,h]
    unfold a at hu
    linarith only [he,mul_le_mul_of_nonneg_left hu hr.le]
  · right
    have hu : H^2 ≤ 4*b := by linarith only [hx,h]
    have hs : n^6 * √(n^5) ≤ 8000000000000 * R * √(D^5) := by
      rw [← le_div_iff₀ (by positivity), mul_div_assoc]
      unfold b at hu
      linarith only [he,mul_le_mul_of_nonneg_left hu hr.le]
    calc
      n^17 = (n^6 * √(n^5))^2 := by rw [mul_pow,sq_sqrt (by positivity)]; ring
      _ ≤ (8000000000000 * R * √(D^5))^2 := pow_le_pow_left₀ (by positivity) hs 2
      _ = _ := by rw [mul_pow,mul_pow,sq_sqrt (by positivity)]

/-- On the stated range a single monomial works for both branches. -/
theorem EitherBound.penalty {n R D : ℝ} (h : EitherBound n R D) (hn : 0 < n)
    (hd : 0 ≤ D) (hsize : R^3 ≤ n^8) :
    n^17 ≤ 64640000^5 * R^2 * D^5 := by
  rcases h with ha|hb
  · have hu := pow_le_pow_left₀ (by positivity) ha 5
    apply le_of_mul_le_mul_left _ (show 0 < n^8 by positivity)
    calc
      n^8 * n^17 = (n^5)^5 := by ring
      _ ≤ _ := hu
      _ = R^3 * (64640000^5 * R^2 * D^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  · exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (sq_nonneg _)) (by positivity))

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {τ : Type v} [Fintype τ]

private theorem normalized (good : Good ι τ)
    (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hC : ∀ t, ‖C t‖ = 1)
    (hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R)
    (hn : 1 ≤ (Fintype.card ι : ℝ)) (hR : (Fintype.card ι : ℝ)^2 ≤ R)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hd : 0 < (∑ t,g t) - (Fintype.card ι : ℝ)^3) :
    EitherBound (Fintype.card ι) R ((∑ t,g t) - (Fintype.card ι : ℝ)^3) := by
  have hn' : 0 < (Fintype.card ι : ℝ) := by linarith
  rcases le_total ((∑ t,g t) - (Fintype.card ι : ℝ)^3)
    ((Fintype.card ι : ℝ)^3/65536) with h | h
  · obtain ⟨H,hh,hrank,hoverlap⟩ := good A B C g hg ha hb hC hid R hr hn' hd h
    exact branches hn' (lt_of_lt_of_le (by positivity) hR)
      hd.le hh hsmall hrank hoverlap
  · exact large hn hR h

/-- The normalized estimate suffices for arbitrary exact complex
decompositions, with the original budget and all zero terms allowed. -/
theorem alternative_complex
    (good : ∀ (σ : Type v) [Fintype σ], Good ι σ)
    (A B C : τ → Matrix ι ι ℂ)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3) :
    EitherBound (Fintype.card ι) R ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3) := by
  classical
  have hn' : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hR : (Fintype.card ι : ℝ)^2 ≤ R :=
    le_trans (by exact_mod_cast GrowthQuantitative.budget A B C hid) hr
  have htau : Fintype.card τ < Fintype.card ι ^ 3 := by
    have h : (Fintype.card τ : ℝ) < (Fintype.card ι : ℝ)^3 := by
      linarith only [hr,hsmall,one_le_pow₀ (n := 3) hn']
    exact_mod_cast h
  have hd := sub_pos.mpr (GrowthExact.strict A B C hid htau)
  let p := fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
  obtain ⟨ht,hg⟩ := dropZeros A B C
  rw [← hg] at hd ⊢
  refine normalized (good (Subtype p))
    (fun t : Subtype p => unitFactor (A t))
    (fun t => unitFactor (B t)) (fun t => unitFactor (C t))
    (fun t => growth (A t) (B t) (C t)) ?_ (fun t => unit_norm _ t.property.1)
    (fun t => unit_norm _ t.property.2.1) (fun t => unit_norm _ t.property.2.2)
    ?_ R ((Nat.cast_le.mpr (Fintype.card_subtype_le p)).trans hr) hn' hR hsmall hd
  · intro t
    unfold growth
    positivity
  · exact Eq.trans (Finset.sum_congr rfl fun t _ => rescale _ _ _ t.property.1 t.property.2.1
      t.property.2.2) (ht.trans hid)

private def liftReal (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (M i j : ℂ)

private theorem lift_norm (M : Matrix ι ι ℝ) : ‖liftReal M‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare, liftReal, Matrix.of_apply, Complex.norm_real]

omit [Fintype ι] in
private theorem lift_id (A B C : τ → Matrix ι ι ℝ)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, term (liftReal (A t)) (liftReal (B t)) (liftReal (C t)) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  have h := congrArg (fun M => (M (i,j,k) (l,m,n) : ℂ)) hid
  simp only [Matrix.sum_apply, term_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.one_apply,apply_ite,Complex.ofReal_one, Complex.ofReal_zero] at h
  simpa only [Matrix.sum_apply, term_apply, liftReal, Matrix.of_apply, Matrix.one_apply,apply_ite] using h

/-- Embedding real entries into ℂ preserves the exact identity and all
three Frobenius norms. No loss in the coefficient constant is incurred. -/
theorem alternative_real
    (good : ∀ (σ : Type v) [Fintype σ], Good ι σ)
    (A B C : τ → Matrix ι ι ℝ)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3) :
    EitherBound (Fintype.card ι) R ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3) := by
  have h := alternative_complex good (fun t => liftReal (A t)) (fun t => liftReal (B t))
    (fun t => liftReal (C t)) (lift_id A B C hid) R hr hn hsmall
  simpa only [lift_norm] using h

#print axioms branches
#print axioms EitherBound.penalty
#print axioms alternative_complex
#print axioms alternative_real
end
end GrowthFinish
