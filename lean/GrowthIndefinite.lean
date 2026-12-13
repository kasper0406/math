import GrowthProjection
import GrowthCaps

/-! A trace estimate for indefinite observables. The frame identity
bounds the energy after multiplying by the observable itself. No
commutation with the covariance or cutoff projection is assumed. -/
namespace GrowthIndefinite
open Matrix GrowthFrame GrowthTranspose GrowthWitness GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {I J τ : Type*} [Fintype I] [Fintype J] [Fintype τ]

theorem matrix_action (M : Matrix I I ℂ) (a : ℝ)
    (h : ∀ x, mass (M *ᵥ x) ≤ a * mass x) (A : Matrix I τ ℂ) :
    ‖M*A‖^2 ≤ a * ‖A‖^2 := by
  rw [rowSquare,rowSquare,sum_comm,sum_comm (s := (univ : Finset I)),mul_sum]
  exact sum_le_sum fun t _ => h (fun i => A i t)

theorem young (U V : Matrix I τ ℂ) (a : ℝ) :
    2*a*(U * Vᴴ).trace.re ≤ ‖U‖^2 + a^2*‖V‖^2 := by
  have he := sq_nonneg ‖U - (a:ℂ) • V‖
  rw [rect_diff,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    conjTranspose_smul,Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  change 0 ≤ _ - 2 * (star (a:ℂ) * (U * Vᴴ).trace).re at he
  rw [Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul] at he
  linarith

theorem tri (U V : Matrix I τ ℂ) : ‖U‖^2 ≤ 2*‖V‖^2 + 2*‖U-V‖^2 := by
  have h := norm_add_le (U-V) V
  rw [sub_add_cancel] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖U-V‖ - ‖V‖)]

variable [DecidableEq I]

/-- Test the identity with a rectangular array of vectors simultaneously. -/
theorem dual_energy (X Y : Matrix I τ ℂ) (M : Matrix J I ℂ) (n : ℝ)
    (he : X * Yᴴ = (n:ℂ) • 1) :
    ‖M*X‖^2 + ‖M*Y‖^2 = 2*n*‖M‖^2 + ‖M*(X-Y)‖^2 := by
  rw [Matrix.mul_sub,rect_diff,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc M X,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    trace_smul,smul_eq_mul,rect_trace]
  change _ = _ + (_ - 2 * ((n:ℂ) * (↑(‖M‖^2) : ℂ)).re)
  rw [Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

omit [DecidableEq I] in
private theorem flip_trace (M : Matrix I I ℂ) (hM : Mᴴ=M) (U V : Matrix I τ ℂ) :
    (M*U*Vᴴ).trace.re = (M*V*Uᴴ).trace.re := by
  rw [← Complex.conj_re,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,hM,trace_mul_cycle',← Matrix.mul_assoc]

/-- If M has operator norm at most a and squared Frobenius norm at
most a f, the exact duality and two frame errors suffice. In particular
this estimate applies to a witness that need not be positive. -/
theorem indefinite (X Y Z : Matrix I τ ℂ) (M : Matrix I I ℂ)
    (n D a f : ℝ) (hn : 0 ≤ n) (ha : 0 < a)
    (he : X*Yᴴ = (n:ℂ) • 1)
    (hxy : ‖X-Y‖^2 ≤ 2*D) (hxz : ‖X-Z‖^2 ≤ 338*D)
    (hm : Mᴴ=M) (hop : ∀ x, mass (M *ᵥ x) ≤ a^2 * mass x)
    (hf : ‖M‖^2 ≤ a*f) :
    (M*(Z*Zᴴ)).trace.re ≤ n*M.trace.re + 3*n*f + 850*a*D := by
  have hz : ‖Z-X‖^2 ≤ 338*D := by rwa [norm_sub_rev]
  have dy : ‖Z-Y‖^2 ≤ 680*D := by
    have hh := tri (Z-Y) (X-Y)
    rw [sub_sub_sub_cancel_right] at hh
    linarith
  have hmx : ‖M*X‖^2 ≤ 2*n*(a*f) + a^2*(2*D) := by
    have ht := matrix_action M _ hop (X-Y)
    linarith only [ht,dual_energy X Y M n he,sq_nonneg ‖M*Y‖,
      mul_le_mul_of_nonneg_left hxy (sq_nonneg a), mul_le_mul_of_nonneg_left hf hn]
  have hmz : ‖M*Z‖^2 ≤ 2*‖M*X‖^2 + 2*a^2*(338*D) := by
    have ht := tri (M*Z) (M*X)
    rw [← Matrix.mul_sub] at ht
    linarith only [ht,matrix_action M _ hop (Z-X),mul_le_mul_of_nonneg_left hz (sq_nonneg a)]
  have t1 := young (M*X) (Z-Y) a
  have t2 := young (M*Z) (Z-X) a
  rw [conjTranspose_sub,Matrix.mul_sub, Matrix.mul_assoc M X Yᴴ,he,Matrix.mul_smul,
    Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at t1
  rw [conjTranspose_sub,Matrix.mul_sub,trace_sub,Complex.sub_re,flip_trace M hm Z X,
    Matrix.mul_assoc M Z Zᴴ] at t2
  apply le_of_mul_le_mul_left _ ha
  linarith only [t1,t2,hmx,hmz,mul_le_mul_of_nonneg_left dy (sq_nonneg a),
    mul_le_mul_of_nonneg_left hz (sq_nonneg a)]

open GrowthCaps
open scoped Kronecker ComplexOrder

variable [DecidableEq J]
  (X Y Z : Matrix (I × J) τ ℂ) (U : Matrix I I ℂ) (V : Matrix J J ℂ)
  (G : Matrix (I × J) (I × J) ℂ) (n D d : ℝ)
  (hn : 0 ≤ n) (hd : 0 < d) (he : X*Yᴴ = (n:ℂ) • 1)
  (hxy : ‖X-Y‖^2 ≤ 2*D) (hxz : ‖X-Z‖^2 ≤ 338*D)
  (hu : U*U=U) (hv : V*V=V) (hG : compress U V G = G) (hcap : Capped G d)
include hn hd he hxy hxz hu hv hG hcap

theorem witness_estimate :
    (witness G * compress U V (Z * Zᴴ)).trace.re ≤
      4*n*frobSq G + 850*d^2*D := by
  obtain ⟨_,hop,hf,ht,hm⟩ := estimates G d hcap.1 hd.le hcap.2.1 hcap.2.2
  have hf' : ‖witness G‖^2 ≤ d^2 * frobSq G := by rw [rowSquare]; exact hf
  have h := indefinite X Y Z (witness G) n D (d^2) (frobSq G) hn (sq_pos_of_pos hd)
    he hxy hxz hm (by rw [← pow_mul]; exact hop) hf'
  rw [ht,Complex.ofReal_re] at h
  have ht' : Vᵀ*Vᵀ = Vᵀ := by rw [← transpose_mul,hv]
  have hs := witness_compress U Vᵀ G hu ht' hG
  rw [compress,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc _ (witness G) _,hs]
  linarith only [h]

variable (g : τ → ℝ) (x : τ → I → ℂ) (y : τ → J → ℂ)
    (hg : ∀ t, 0 ≤ g t) (hmass : ∀ t, mass (x t) * mass (y t) ≤ 1)
    (hz : compress U V (Z*Zᴴ) = covariance g (fun t => pair (x t) (star (y t))))
    (hdom : (compress U V (Z * Zᴴ) - G).PosSemidef)
include hg hmass hz hdom

/-- The covariance bound before scalar absorption. The product-vector
representation is required only after projection. -/
theorem quartic :
    (frobSq G)^2 ≤ (∑ t, g t) * (witness G * compress U V (Z * Zᴴ)).trace.re ∧
    (witness G * compress U V (Z * Zᴴ)).trace.re ≤ 4*n*frobSq G + 850*d^2*D := by
  refine ⟨?_,witness_estimate X Y Z U V G n D d hn hd he hxy hxz hu hv hG hcap⟩
  have hgg := GrowthSpectral.trace_square_le hcap.1 hdom
  have hh : Gᴴ = G := hcap.1.isHermitian.eq
  change (G*G).trace.re ≤ (G*compress U V (Z*Zᴴ)).trace.re at hgg
  rw [trace_square G hh,Complex.ofReal_re] at hgg
  refine (pow_le_pow_left₀ (show 0 ≤ frobSq G from sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (hgg.trans (Complex.re_le_norm _)) 2).trans ?_
  rw [hz]
  simpa only [one_pow,mul_one] using weighted_bound G hh g (fun _ => 1) hg x y hmass

omit hn hd he hxy hxz hu hv hG hcap hg hmass hz hdom in
private theorem absorb {n S f w b : ℝ} (hs : 0 ≤ S) (hb : 0 ≤ b)
    (hw : f^2 ≤ S*w) (hh : w ≤ 4*n*f + b) : w ≤ 16*n^2*S + 2*b := by
  rcases hs.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_add]
    rw [← h,zero_mul] at hw
    have hz : f = 0 := by nlinarith
    rw [hz,mul_zero,zero_add] at hh
    linarith
  apply le_of_mul_le_mul_left _ h
  linarith only [hw,mul_le_mul_of_nonneg_left hh h.le,sq_nonneg (f-4*n*S)]

/-- One estimate controls all reweightings, including square roots
of nonuniform cutoffs used for the high directions. -/
theorem weighted (hD : 0 ≤ D) (c : τ → ℝ) :
    ‖(G * covariance (fun t => g t * c t) (fun t => pair (x t) (star (y t)))).trace‖^2 ≤
      (∑ t, g t * c t ^ 2) * (16*n^2*(∑ t, g t) + 1700*d^2*D) := by
  obtain ⟨hl,hr⟩ := quartic X Y Z U V G n D d hn hd he hxy hxz hu hv hG hcap
    g x y hg hmass hz hdom
  have hh := absorb (sum_nonneg fun t _ => hg t)
    (show 0 ≤ 850*d^2*D by positivity) hl hr
  rw [hz] at hh
  refine (weighted_bound G hcap.1.isHermitian.eq g c hg x y hmass).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hh])
    (sum_nonneg fun i _ => mul_nonneg (hg i) (sq_nonneg _))

#print axioms dual_energy
#print axioms indefinite
#print axioms witness_estimate
#print axioms quartic
#print axioms weighted
end
end GrowthIndefinite
