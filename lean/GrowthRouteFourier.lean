import GrowthRouteProbe

/-! Fourier shared-leg substitution with an arbitrary interpolation point
per copy. Fully general changes of the output terms are allowed within a
batch, as long as they preserve the displayed matched coefficients. -/
namespace GrowthRoute.Digits
open Finset Matrix GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {q d b : ℕ} {τ ρ β : Type*}
  [Fintype τ] [Fintype ρ] [Fintype β]

/-- Main characters need not be primitive or distinct. The phases in the four
extra digits and the interpolation point are arbitrary. -/
structure Copy (q b : ℕ) where
  z : Coord q → ℂ
  za : Fin 4 → ℂ
  t : ℂ
  unit : ∀ l, ‖z l‖ = 1
  period : ∀ l, z l ^ (2*(b:ℤ)) = 1

def coeff (r : Copy q b) (h : Word q b) (p : Point q b) : ℂ :=
  (∏ l, (r.z l)^(freq h p l)) * (∏ l, (r.za l)^(aux h p l)) * r.t^(degree h p)

def codePhase (r : Copy q b) (x : Code q d) : ℂ :=
  ∏ l, r.z l ^ (2*((x l).val : ℤ))

theorem phase_unit (r : Copy q b) (x : Code q d) : ‖codePhase r x‖ = 1 := by
  simp [codePhase,norm_prod,norm_zpow,r.unit]

theorem freq_phase (r : Copy q b) (c : Coord q) (x y : Code q d) :
    (∏ l, r.z l ^ (offset b c x y l)) = codePhase r x * star (codePhase r y) := by
  have he : star (codePhase r y) = (codePhase r y)⁻¹ :=
    (Complex.inv_eq_conj (phase_unit r y)).symm
  rw [he, ← div_eq_mul_inv,codePhase,codePhase, ← prod_div_distrib]
  refine prod_congr rfl fun l _ => ?_
  have h0 : r.z l ≠ 0 := norm_ne_zero_iff.mp (by rw [r.unit]; norm_num)
  have hc : r.z l ^ (if l = c then (2:ℤ)*b else 0) = 1 := by
    split
    · exact r.period l
    · simp
  rw [offset,zpow_sub₀ h0,hc,div_one,mul_sub,zpow_sub₀ h0]

variable [NeZero b] [NeZero d]

theorem coeff_probe (hb : 100*((q:ℤ)+1)*d ≤ b)
    (r : Copy q b) (c : Coord q) (a : Free q d) (x y : Code q d)
    (hy : y ∈ tag c x) (u : Free q d × Free q d) :
    coeff r (label c a) (point c a x (y,u)) =
      codePhase r x * star (codePhase r y) := by
  unfold coeff
  rw [degree_point hb _ _ _ _ hy]
  simp only [aux_point,zpow_zero,prod_const_one,mul_one]
  rw [← freq_phase r c]
  exact prod_congr rfl fun l _ => by rw [freq_point hb c a x (y,u) hy]

def frame (d : ℕ) (r : τ → Copy q b) (g : τ → ℝ) : Matrix τ (Code q d) ℂ :=
  Matrix.of fun t x => (Real.sqrt (g t) : ℂ) * star (codePhase (r t) x)

omit [NeZero b] [NeZero d] [Fintype τ] in
theorem frame_sq (r : τ → Copy q b) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (t : τ)
    (x : Code q d) : ‖frame d r g t x‖^2 = g t := by
  simp [frame,phase_unit,Real.sq_sqrt,hg]

omit [NeZero b] [NeZero d] in
theorem frame_gram (r : τ → Copy q b) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (x y : Code q d) :
    ((frame d r g)ᴴ * frame d r g) x y =
      ∑ t, (g t : ℂ) * (codePhase (r t) x * star (codePhase (r t) y)) := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [frame,Matrix.of_apply,conjTranspose_apply,star_mul,star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hs : (Real.sqrt (g t) : ℂ)^2 = g t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hg _)]
  rw [← hs]
  ring

abbrev Output (q b : ℕ) := Out ℂ (Word q b) (Word q b)

theorem detects (hb : 100*((q:ℤ)+1)*d ≤ b)
    (r : τ → Copy q b) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (v : ρ → Output q b)
    (he : ∀ h p, entry v h p = ∑ t, (g t : ℂ) * coeff (r t) h p) :
    Detects (probe hb) (frame d r g) v 1 := by
  intro c a x y hy u
  rw [he,frame_gram r g hg,one_pow,one_mul]
  simp only [probe,coeff_probe hb _ _ _ _ _ hy]
  exact le_rfl

/-- An interpolation-aware restriction on the total output growth of
arbitrary batched recompilations of the mixed-radix Fourier substitution.
The input weights are normalized across batches, including interpolation. -/
theorem fourier (hb : 100*((q:ℤ)+1)*d ≤ b)
    (K : ℝ) (hk : 0 ≤ K) (hk' : 2*K ≤ (d:ℝ)^(q+1))
    (r : τ → Copy q b) (g : β → τ → ℝ) (hg : ∀ i t, 0 ≤ g i t)
    (he : ∀ i, (∑ t, g i t)^2 ≤ K * ∑ t, (g i t)^2)
    (hm : ∑ i, ∑ t, g i t = 1) (v : β → ρ → Output q b)
    (hv : ∀ i h p, entry (v i) h p = ∑ t, (g i t : ℂ) * coeff (r t) h p) :
    (d:ℝ)^(5*q+1) ≤ 4*((q:ℝ)+1)*K*(∑ i, growth (v i))^2 := by
  have hcard : (Fintype.card (Code q d) : ℝ) = (d:ℝ)^(q+1) := by
    simp [Code,Coord]
  have ht := batches (probe hb) covers K hk (hcard.ge.trans' hk') g
    (fun i => frame d r (g i)) v
    (fun i => frame_sq r (g i) (hg i)) he (fun i => detects hb r (g i) (hg i) (v i) (hv i)) hm
  rw [hcard] at ht
  simp only [Free,Coord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at ht
  convert ht using 1
  ring

#print axioms fourier
end
end GrowthRoute.Digits
