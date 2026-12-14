import GrowthBasisDualTriple

/-! Any restriction of a frame has the same coherence and Bessel
bounds. On a threshold set, only the restricted Gram bound is needed. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

variable {D : τ → Matrix ι ι ℂ} {μ m : ℝ} (h : Frame D μ m)

include h in
theorem restrict (S : Finset τ) : Frame (fun t : S => D t) μ m := by
  refine ⟨h.nonneg,fun t => h.unit _,fun t s ht => h.pair _ _ (fun he => ht (Subtype.ext he)),?_⟩
  intro Z
  change ∑ t ∈ S.attach, ‖((D t.val)ᴴ * Z).trace‖^2 ≤ _
  rw [sum_attach S (fun t => ‖((D t)ᴴ * Z).trace‖^2)]
  exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (h.bessel Z)

theorem read_self (z : ℂ) : star z * z = ((‖z‖^2:ℝ):ℂ) := by
  rw [Complex.star_def,Complex.conj_mul']
  push_cast
  ring

include h in
theorem energy (Z : M) (hz : ‖Z‖ = 1) :
    ∑ t, ‖((D t)ᴴ * Z).trace‖^2 ≤ 1 + μ * Fintype.card τ := by
  let x (t) := ((D t)ᴴ * Z).trace
  let W := ∑ t, x t • D t
  let S := ∑ t, ‖x t‖^2
  have he : (Wᴴ * Z).trace = (S:ℂ) := by
    simp only [W,conjTranspose_sum,Finset.sum_mul,trace_sum,conjTranspose_smul,
      Matrix.smul_mul,trace_smul,smul_eq_mul,S,Complex.ofReal_sum]
    exact sum_congr rfl fun t _ => read_self (x t)
  have hs : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hp := trace_bound W Z
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,hz,mul_one] at hp
  have hg := gram h x
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ : τ => (1:ℝ)) (fun t => ‖x t‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hb
  have huw : ‖W‖^2 ≤ S + μ*((Fintype.card τ:ℝ)*S) :=
    hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb h.nonneg))
  change S ≤ _
  rcases hs.eq_or_lt with he|hs'
  · rw [← he]
    exact add_nonneg zero_le_one (mul_nonneg h.nonneg (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ hs'
  linarith only [pow_le_pow_left₀ hs hp 2,huw]

include h in
theorem size (Z : M) (hz : ‖Z‖ = 1) (u : ℝ) (hu : 0 < u) (hu' : 2*μ ≤ u^2) :
    let S := univ.filter (fun t => u ≤ ‖((D t)ᴴ * Z).trace‖)
    (S.card:ℝ) * u^2 ≤ 2 := by
  intro S
  have hl : ∑ _ : S, u^2 ≤ ∑ t : S, ‖((D t.val)ᴴ * Z).trace‖^2 :=
    sum_le_sum fun t _ => pow_le_pow_left₀ hu.le (mem_filter.mp t.property).2 2
  have hh := hl.trans (energy (restrict h S) Z hz)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg S.card)]

#print axioms restrict
#print axioms energy
#print axioms size
end
end GrowthBasis.Dual
