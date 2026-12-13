import GrowthProjection
import GrowthSpectral

/-! Signed dual tests for an exact finite dictionary representation.
The certificate is weak duality for a fixed dictionary. The spectral
projection is on the label space of the dictionary, not its output space. -/
namespace GrowthDual
open Matrix Finset GrowthFrame GrowthSpectral
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*} [Fintype I] [Fintype τ]

def oneNorm (x : Matrix τ Unit 𝕜) : ℝ := ∑ t, ‖x t ()‖

def peak (x : Matrix τ Unit 𝕜) : ℝ := ‖fun t => x t ()‖

def coeff (𝕜 : Type*) [RCLike 𝕜] (g : τ → ℝ) : Matrix τ Unit 𝕜 :=
  Matrix.of fun t _ => (g t : 𝕜)

theorem one_sq (x : Matrix τ Unit 𝕜) :
    oneNorm x ^ 2 ≤ Fintype.card τ * ‖x‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : τ => (1 : ℝ)) (fun t => ‖x t ()‖)
  simpa only [oneNorm,GrowthAlignment.rowSquare,Fintype.sum_unique,one_mul,one_pow,
    sum_const,card_univ,nsmul_eq_mul,mul_one] using h

theorem pairing (x z : Matrix τ Unit 𝕜) (m : ℝ) (hz : ∀ t, ‖z t ()‖ ≤ m) :
    RCLike.re (xᴴ*z).trace ≤ oneNorm x * m := by
  simp only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply,
    map_sum, conjTranspose_apply, oneNorm, sum_mul]
  apply sum_le_sum
  intro t _
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hz t) (norm_nonneg _)

theorem signed_pairing (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (z : Matrix τ Unit 𝕜)
    (m : ℝ) (hz : ∀ t, RCLike.re (z t ()) ≤ m) :
    RCLike.re ((coeff 𝕜 g)ᴴ*z).trace ≤ (∑ t, g t) * m := by
  simp only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply,
    map_sum, conjTranspose_apply, coeff,Matrix.of_apply,RCLike.star_def,RCLike.conj_ofReal,
    RCLike.re_ofReal_mul,sum_mul]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hz t) (hg t)

theorem trace_energy (x : Matrix I Unit 𝕜) :
    RCLike.re (xᴴ*x).trace = ‖x‖^2 := by
  rw [trace_mul_comm,rect_trace,RCLike.ofReal_re]

variable (X : Matrix I τ 𝕜) (w : Matrix τ Unit 𝕜) (T : Matrix I Unit 𝕜)

theorem dual_identity (h : X*w = T) (y : Matrix τ Unit 𝕜) :
    ‖T‖^2 = RCLike.re (wᴴ*(Xᴴ*T - Xᴴ*X*y)).trace + RCLike.re (yᴴ*(Xᴴ*T)).trace := by
  have he : RCLike.re (wᴴ*(Xᴴ*X*y)).trace = RCLike.re (yᴴ*(Xᴴ*T)).trace := by
    have hm : wᴴ*(Xᴴ*X*y) = (yᴴ*(Xᴴ*T))ᴴ := by
      rw [← h,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hm, trace_conjTranspose]
    simp [RCLike.star_def]
  rw [Matrix.mul_sub,trace_sub,map_sub,he,sub_add_cancel,← Matrix.mul_assoc,
    ← conjTranspose_mul,h,trace_energy]

/-- Every residual supplies a dual test for the coefficient one-norm. -/
theorem certificate (h : X*w = T) (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (y : Matrix τ Unit 𝕜) :
    ‖T‖^2 - oneNorm y ≤ oneNorm w * peak (Xᴴ*T-Xᴴ*X*y) := by
  have h1 := pairing w (Xᴴ*T-Xᴴ*X*y) (peak (Xᴴ*T-Xᴴ*X*y)) (fun t =>
    norm_le_pi_norm (fun i => (Xᴴ*T-Xᴴ*X*y) i ()) t)
  have h2 := pairing y _ 1 hb
  linarith only [h1,h2,dual_identity X w T h y]

/-- For nonnegative coefficients only the upper real tail of a residual
matters. A large negative correlation need not be charged. -/
theorem signed_certificate (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (h : X*coeff 𝕜 g = T)
    (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (y : Matrix τ Unit 𝕜) (m : ℝ)
    (hm : ∀ t, RCLike.re ((Xᴴ*T-Xᴴ*X*y) t ()) ≤ m) :
    ‖T‖^2 - oneNorm y ≤ (∑ t, g t) * m := by
  have h1 := signed_pairing g hg _ m hm
  have h2 := pairing y _ 1 hb
  linarith only [h1,h2,dual_identity X _ T h y]

variable [DecidableEq τ]

/-- Spectral projection onto the labels with Gram eigenvalue at most s. -/
def small (s : ℝ) := low (posSemidef_conjTranspose_mul_self X) s

private theorem comm {G : Matrix τ τ 𝕜} (hz : G.PosSemidef) (s : ℝ) :
    G * high hz s = high hz s * G := by
  have he := (excess_psd hz s).isHermitian.eq
  rw [excess_eq,conjTranspose_sub,conjTranspose_mul,high_adj,hz.isHermitian.eq,
    conjTranspose_smul, high_adj,RCLike.star_def,RCLike.conj_ofReal] at he
  exact sub_left_inj.mp he

private theorem scalar_step {s r z y : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h1 : z^2 ≤ r * y) (h2 : s * y ≤ z) : z ≤ r/s := by
  apply (le_div_iff₀ hs).mpr
  rcases hz.eq_or_lt with he | hp
  · rwa [← he,zero_mul]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hr]

theorem discarded (h : X*w = T) (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    let y := w - small X s * w
    oneNorm y ≤ Fintype.card τ / s ∧ ‖T-X*(small X s*w)‖^2 ≤ Fintype.card τ / s ∧
      Xᴴ*T - Xᴴ*X*y = small X s * (Xᴴ*T) := by
  intro y
  let G := Xᴴ*X
  have hz : G.PosSemidef := posSemidef_conjTranspose_mul_self X
  let P := high hz s
  have hp : Pᴴ=P := high_adj hz s
  have hi : P*P=P := high_idem hz s
  have hc : G*P=P*G := comm hz s
  have hy : y = P*w := by
    unfold y small low
    rw [Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]
  have hw : wᴴ * (P*w) = yᴴ*y := by
    rw [hy,conjTranspose_mul,hp,Matrix.mul_assoc,← Matrix.mul_assoc P P,hi]
  have hb' : Xᴴ*T = G*w := by rw [← h, ← Matrix.mul_assoc]
  have hyb : yᴴ*(Xᴴ*T) = wᴴ*((P*G)*w) := by
    rw [hb',hy,conjTranspose_mul,hp,Matrix.mul_assoc,Matrix.mul_assoc P G]
  have he : ‖X*y‖^2 = RCLike.re (yᴴ*(Xᴴ*T)).trace := by
    have hh : P*G*P=P*G := by rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,hi]
    rw [← trace_energy,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ X y]
    change RCLike.re (yᴴ*(G*y)).trace = _
    rw [hyb,hy,conjTranspose_mul,hp,Matrix.mul_assoc,← Matrix.mul_assoc P G,
      ← Matrix.mul_assoc (P*G) P,hh]
  have he' : ‖X*y‖^2 ≤ oneNorm y := by
    rw [he]
    simpa only [mul_one] using pairing y _ 1 hb
  have hmass : s*‖y‖^2 ≤ ‖X*y‖^2 := by
    have hpos := (RCLike.nonneg_iff.mp
      ((excess_psd hz s).conjTranspose_mul_mul_same w).trace_nonneg).1
    rw [excess_eq,Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,hw,← hyb,trace_sub,map_sub,trace_smul,smul_eq_mul,
      RCLike.re_ofReal_mul,trace_energy,← he,sub_nonneg] at hpos
    exact hpos
  have h1 := scalar_step hs (Nat.cast_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    (one_sq y) (hmass.trans he')
  refine ⟨h1,?_,?_⟩
  · have err : T-X*(small X s*w) = X*y := by rw [← h,← Matrix.mul_sub]
    rw [err]
    exact he'.trans h1
  · rw [hb',hy,small,low,Matrix.sub_mul,Matrix.one_mul]
    change G*w - G*(P*w) = G*w - P*(G*w)
    rw [← Matrix.mul_assoc G P,hc,Matrix.mul_assoc P G]

theorem spectral (h : X*w = T) (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    ‖T‖^2 - Fintype.card τ / s ≤ oneNorm w * peak (small X s * (Xᴴ*T)) := by
  obtain ⟨hy,_,he⟩ := discarded X w T h hb s hs
  have h0 := certificate X w T h hb (w - small X s*w)
  rw [he] at h0
  exact (sub_le_sub_left hy _).trans h0

theorem signed_spectral (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (h : X*coeff 𝕜 g = T)
    (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (s : ℝ) (hs : 0 < s) (m : ℝ)
    (hm : ∀ t, RCLike.re ((small X s * (Xᴴ*T)) t ()) ≤ m) :
    ‖T‖^2 - Fintype.card τ / s ≤ (∑ t, g t) * m := by
  obtain ⟨hy,_,he⟩ := discarded X _ T h hb s hs
  refine (sub_le_sub_left hy _).trans (signed_certificate X T g hg h hb _ m ?_)
  rwa [he]

#print axioms certificate
#print axioms signed_certificate
#print axioms discarded
#print axioms spectral
#print axioms signed_spectral
end
end GrowthDual
