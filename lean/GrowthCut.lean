import GrowthExact
import Mathlib.Tactic.GCongr

/-! Frobenius estimates for the cyclic rearrangement and its orthogonal pieces. -/
namespace GrowthCut
open GrowthExact Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem add_sq (X Y : Matrix ι ι 𝕜) :
    ‖X+Y‖^2 = ‖X‖^2 + ‖Y‖^2 + 2 * RCLike.re (X*Yᴴ).trace := by
  have hc : Y * Xᴴ = (X * Yᴴ)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have h := congrArg RCLike.re (square_trace (X+Y))
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, square_trace, square_trace,
    hc,trace_conjTranspose] at h
  simp [RCLike.star_def] at h
  linarith

theorem trace_bound (X Y : Matrix ι ι 𝕜) :
    RCLike.re (X*Y).trace ≤ ‖X‖ * ‖Y‖ := by
  by_cases hx : X = 0
  · simp [hx]
  by_cases hy : Y = 0
  · simp [hy]
  have h := add_sq ((‖Y‖ : 𝕜) • X) (-((‖X‖ : 𝕜) • Yᴴ))
  have hf := (sq_nonneg _).trans_eq h
  rw [norm_neg,norm_smul,norm_smul, RCLike.norm_ofReal,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg X),abs_of_nonneg (norm_nonneg Y), frobenius_norm_conjTranspose,
    conjTranspose_neg, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def,
    RCLike.conj_ofReal, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, trace_neg,
    trace_smul,trace_smul, smul_eq_mul,smul_eq_mul,map_neg,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul] at hf
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  linarith only [hf]

omit [DecidableEq ι] in
theorem term_pair (A B C X Y Z : Matrix ι ι 𝕜) :
    (term A B C * (term X Y Z)ᴴ).trace =
      (A * Xᴴ).trace * ((B * Yᴴ).trace * (C * Zᴴ).trace) := by
  let e : (ι × ι × ι) ≃ (ι × ι × ι) :=
    ⟨fun x => (x.2.1, x.2.2, x.1), fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩
  unfold term
  rw [conjTranspose_submatrix]
  change ((A ⊗ₖ (B ⊗ₖ C)).submatrix id e * (X ⊗ₖ (Y ⊗ₖ Z))ᴴ.submatrix e id).trace = _
  rw [submatrix_mul_equiv,submatrix_id_id,conjTranspose_kronecker,conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker]

theorem term_norm (A B C : Matrix ι ι 𝕜) :
    ‖term A B C‖ = ‖A‖ * ‖B‖ * ‖C‖ := by
  have h := term_pair A B C A B C
  rw [square_trace,square_trace,square_trace,square_trace,← RCLike.ofReal_mul,
    ← RCLike.ofReal_mul,RCLike.ofReal_inj] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h]; ring

omit [DecidableEq ι] in
theorem orth (P X : Matrix ι ι 𝕜) (ha : Pᴴ=P) (hi : P*P=P) :
    ((X-P*X) * (P*X)ᴴ).trace = 0 := by
  rw [conjTranspose_mul,ha, ← Matrix.mul_assoc,trace_mul_cycle, Matrix.mul_sub P,
    ← Matrix.mul_assoc P P, hi,sub_self, Matrix.zero_mul,trace_zero]

theorem contract (P X : Matrix ι ι 𝕜) (ha : Pᴴ=P) (hi : P*P=P) :
    ‖P*X‖ ≤ ‖X‖ ∧ ‖X-P*X‖ ≤ ‖X‖ := by
  have h := add_sq (X-P*X) (P*X)
  rw [orth P X ha hi,sub_add_cancel,map_zero] at h
  constructor
  · nlinarith [norm_nonneg X, sq_nonneg ‖X-P*X‖]
  · nlinarith [norm_nonneg X, sq_nonneg ‖P*X‖]

theorem projected_trace (Q K M : Matrix ι ι 𝕜)
    (hq : Qᴴ=Q) (hi : Q*Q=Q) (hk : Kᴴ=K) (hki : K*K=K) (hm : K*M=M) :
    RCLike.re (Q*M).trace ≤ Real.sqrt (RCLike.re K.trace) * ‖M‖ := by
  have he : ‖K‖^2 = RCLike.re K.trace := by
    have h := square_trace K
    rw [hk,hki] at h
    rw [h, RCLike.ofReal_re]
  calc
    _ = RCLike.re (Q*K*M).trace := by rw [Matrix.mul_assoc,hm]
    _ ≤ ‖Q*K‖ * ‖M‖ := trace_bound _ _
    _ ≤ ‖K‖ * ‖M‖ := mul_le_mul_of_nonneg_right (contract Q K hq hi).1 (norm_nonneg _)
    _ = _ := by rw [← he, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
theorem axes (P Q R : Matrix ι ι 𝕜)
    (ha : Pᴴ=P) (hb : Qᴴ=Q) (hc : Rᴴ=R)
    (hi : P*P=P) (hj : Q*Q=Q) (hk : R*R=R) :
    let K := P ⊗ₖ (Q ⊗ₖ R)
    Kᴴ=K ∧ K*K=K ∧ K.trace=P.trace * (Q.trace * R.trace) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_kronecker,conjTranspose_kronecker,ha,hb,hc]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul,hi,hj,hk]
  · rw [trace_kronecker,trace_kronecker]

theorem one_tail (L : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
    (hl : Lᴴ=L) (hm : L*L=L)
    (P Q R A B C : Matrix ι ι 𝕜)
    (ha : Pᴴ=P) (hb : Qᴴ=Q) (hc : Rᴴ=R)
    (hi : P*P=P) (hj : Q*Q=Q) (hk : R*R=R)
    (ht : P.trace * (Q.trace * R.trace) = Fintype.card ι)
    (hf : P*A=A) (hg : Q*B=B) (hh : R*C=C) :
    RCLike.re (L * term A B C).trace ≤ Real.sqrt (Fintype.card ι) * (‖A‖*‖B‖*‖C‖) := by
  obtain ⟨e,f,g⟩ := axes P Q R ha hb hc hi hj hk
  have h := projected_trace L _ (term A B C) hl hm e f (by rw [term_act,hf,hg,hh])
  rwa [g,ht,RCLike.natCast_re,term_norm] at h

theorem tri (A B C : Matrix ι ι 𝕜) :
    RCLike.re (term A B C).trace ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  rw [term_trace, mul_assoc]
  exact (trace_bound _ _).trans (mul_le_mul_of_nonneg_left (frobenius_norm_mul B C) (norm_nonneg _))

theorem three_orthogonal (X Y Z : Matrix ι ι 𝕜)
    (hxy : (X * Yᴴ).trace = 0) (hxz : (X * Zᴴ).trace = 0) (hyz : (Y * Zᴴ).trace = 0) :
    ‖X+Y+Z‖^2 = ‖X‖^2 + ‖Y‖^2 + ‖Z‖^2 := by
  rw [add_sq, add_sq, Matrix.add_mul, trace_add, hxy, hxz, hyz]
  simp

/-- Orthogonal grouping of the two- and three-tail pieces. -/
theorem tails (H : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
    (A B C X Y Z : Matrix ι ι 𝕜) (r d : ℝ) (hr : ‖H‖^2 ≤ r) (hd : 0 ≤ d)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1)
    (hx : ‖X‖^2 ≤ 2*d) (hy : ‖Y‖^2 ≤ 2*d) (hz : ‖Z‖^2 ≤ 2*d)
    (ho : (X*Aᴴ).trace = 0) (hp : (Y*Bᴴ).trace = 0) :
    RCLike.re ((1-H) * (term X Y C + term X B Z + term A Y Z)).trace ≤
      (6 + Real.sqrt (12*r))*d := by
  have hn := (sq_nonneg ‖H‖).trans hr
  have hs : Real.sqrt (2*d) * Real.sqrt (2*d) = 2*d :=
    Real.mul_self_sqrt (by positivity)
  have he : ‖X‖*‖Y‖*‖C‖ ≤ 2*d := by
    calc
      _ ≤ Real.sqrt (2*d) * Real.sqrt (2*d) * 1 := by
        gcongr
        · exact Real.le_sqrt_of_sq_le hx
        · exact Real.le_sqrt_of_sq_le hy
      _ = _ := by rw [hs,mul_one]
  have hf : ‖X‖*‖B‖*‖Z‖ ≤ 2*d := by
    calc
      _ ≤ Real.sqrt (2*d) * 1 * Real.sqrt (2*d) := by
        gcongr
        · exact Real.le_sqrt_of_sq_le hx
        · exact Real.le_sqrt_of_sq_le hz
      _ = _ := by rw [mul_one,hs]
  have hg : ‖A‖*‖Y‖*‖Z‖ ≤ 2*d := by
    calc
      _ ≤ 1 * Real.sqrt (2*d) * Real.sqrt (2*d) := by
        gcongr
        · exact Real.le_sqrt_of_sq_le hy
        · exact Real.le_sqrt_of_sq_le hz
      _ = _ := by rw [one_mul,hs]
  let W := term X Y C + term X B Z + term A Y Z
  have hw : RCLike.re W.trace ≤ 6*d := by
    unfold W
    rw [trace_add, trace_add, map_add, map_add]
    linarith only [(tri X Y C).trans he,(tri X B Z).trans hf,(tri A Y Z).trans hg]
  have hw2 : ‖W‖^2 ≤ 12*d^2 := by
    unfold W
    rw [three_orthogonal,term_norm,term_norm,term_norm]
    · linarith only [pow_le_pow_left₀ (by positivity) he 2,
        pow_le_pow_left₀ (by positivity) hf 2,pow_le_pow_left₀ (by positivity) hg 2]
    all_goals simp only [term_pair,ho,hp,mul_zero,zero_mul]
  have hl : ‖H‖ * ‖W‖ ≤ Real.sqrt (12*r)*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ r * (12*d^2) := mul_le_mul hr hw2 (sq_nonneg _) hn
      _ = _ := by ring
  have hm := trace_bound (-H) W
  rw [norm_neg] at hm
  change RCLike.re ((1-H) * W).trace ≤ _
  rw [sub_eq_add_neg, Matrix.add_mul, Matrix.one_mul, trace_add, map_add]
  linarith only [hm,hl,hw]

omit [Fintype ι] [DecidableEq ι] in
theorem split (A B C X Y Z : Matrix ι ι 𝕜) :
    term A B C =
      term X Y Z +
      (term (A-X) Y Z + term X (B-Y) Z + term X Y (C-Z)) +
      (term (A-X) (B-Y) C + term (A-X) Y (C-Z) + term X (B-Y) (C-Z)) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [Matrix.add_apply,term_apply,Matrix.sub_apply]
  ring

/-- Approximation error tested against the orthogonal complement of
a subspace containing the leading support. -/
theorem estimate (H : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜)
    (P Q R A B C : Matrix ι ι 𝕜) (r d : ℝ)
    (hH : Hᴴ=H) (hI : H*H=H) (hr : ‖H‖^2 ≤ r)
    (hfix : H * (P ⊗ₖ (Q ⊗ₖ R)) = P ⊗ₖ (Q ⊗ₖ R))
    (hP : Pᴴ=P ∧ P*P=P ∧ P.trace=1 ∧ ‖A-P*A‖^2 ≤ 2*d)
    (hQ : Qᴴ=Q ∧ Q*Q=Q ∧ Q.trace=1 ∧ ‖B-Q*B‖^2 ≤ 2*d)
    (hR : Rᴴ=R ∧ R*R=R ∧ R.trace=1 ∧ ‖C-R*C‖^2 ≤ 2*d)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1) :
    RCLike.re ((1-H) * term A B C).trace ≤
      3 * Real.sqrt (Fintype.card ι) * Real.sqrt (2*d) + (6+Real.sqrt (12*r))*d := by
  obtain ⟨pa,pi,pt,px⟩ := hP
  obtain ⟨qa,qi,qt,qy⟩ := hQ
  obtain ⟨ra,ri,rt,rz⟩ := hR
  have hd : 0 ≤ d := by linarith [sq_nonneg ‖A - P*A‖]
  have xl := (contract P A pa pi).1.trans ha
  have yl := (contract Q B qa qi).1.trans hb
  have zl := (contract R C ra ri).1.trans hc
  have xf : P * (P*A) = P*A := by rw [← Matrix.mul_assoc,pi]
  have yf : Q * (Q*B) = Q*B := by rw [← Matrix.mul_assoc,qi]
  have zf : R * (R*C) = R*C := by rw [← Matrix.mul_assoc,ri]
  have hl : (1-H)ᴴ = 1-H := by rw [conjTranspose_sub,conjTranspose_one,hH]
  have hm : (1-H)*(1-H) = 1-H := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hI,sub_self,sub_zero]
  have h0 : (1-H)*term (P*A) (Q*B) (R*C) = 0 := by
    rw [← term_act, ← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hfix,sub_self,Matrix.zero_mul]
  have h1 := one_tail _ hl hm 1 Q R (A-P*A) (Q*B) (R*C)
    (conjTranspose_one) qa ra (Matrix.one_mul _) qi ri (by simp [qt,rt])
    (Matrix.one_mul _) yf zf
  have h2 := one_tail _ hl hm P 1 R (P*A) (B-Q*B) (R*C)
    pa (conjTranspose_one) ra pi (Matrix.one_mul _) ri (by simp [pt,rt])
    xf (Matrix.one_mul _) zf
  have h3 := one_tail _ hl hm P Q 1 (P*A) (Q*B) (C-R*C)
    pa qa (conjTranspose_one) pi qi (Matrix.one_mul _) (by simp [pt,qt])
    xf yf (Matrix.one_mul _)
  have ex : ‖A-P*A‖*‖Q*B‖*‖R*C‖ ≤ Real.sqrt (2*d) := by
    simpa only [mul_one] using
      (show ‖A-P*A‖*‖Q*B‖*‖R*C‖ ≤ Real.sqrt (2*d)*1*1 by
        gcongr; exact Real.le_sqrt_of_sq_le px)
  have ey : ‖P*A‖*‖B-Q*B‖*‖R*C‖ ≤ Real.sqrt (2*d) := by
    simpa only [mul_one,one_mul] using
      (show ‖P*A‖*‖B-Q*B‖*‖R*C‖ ≤ 1*Real.sqrt (2*d)*1 by
        gcongr; exact Real.le_sqrt_of_sq_le qy)
  have ez : ‖P*A‖*‖Q*B‖*‖C-R*C‖ ≤ Real.sqrt (2*d) := by
    simpa only [one_mul] using
      (show ‖P*A‖*‖Q*B‖*‖C-R*C‖ ≤ 1*1*Real.sqrt (2*d) by
        gcongr; exact Real.le_sqrt_of_sq_le rz)
  have h4 := tails H (P*A) (Q*B) C (A-P*A) (B-Q*B) (C-R*C) r d hr hd xl yl hc px qy rz
    (orth P A pa pi) (orth Q B qa qi)
  rw [split A B C (P*A) (Q*B) (R*C), Matrix.mul_add, Matrix.mul_add, h0, zero_add,
    Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, map_add, map_add, map_add]
  have nn := Real.sqrt_nonneg (Fintype.card ι)
  linarith only [h1.trans (mul_le_mul_of_nonneg_left ex nn),
    h2.trans (mul_le_mul_of_nonneg_left ey nn), h3.trans (mul_le_mul_of_nonneg_left ez nn),h4]

#print axioms term_pair
#print axioms term_norm
#print axioms projected_trace
#print axioms tails
#print axioms estimate
end
end GrowthCut
