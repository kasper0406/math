import GrowthEigenPeel

/-! Spectral interpolation on a three-cycle. The fourth-power bound
works for every real observable dominated in modulus by the eigenvalue modulus. -/
namespace GrowthEigen
open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem combine2 {x y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have hh : 2*x*y ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
    nlinarith only [h, sq_nonneg (a*d-b*c)]
  linarith only [hh,hx,hy]

private theorem split4 {x a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^4 ≤ a*b*c*d) : x^2 ≤ Real.sqrt (a*b) * Real.sqrt (c*d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb),Real.sq_sqrt (mul_nonneg hc hd),
    ← pow_mul,← mul_assoc]
  exact hx

theorem combine4 {x y a b c d e f g h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hx : x^4 ≤ a*b*c*d) (hy : y^4 ≤ e*f*g*h) :
    (x+y)^4 ≤ (a+e)*(b+f)*(c+g)*(d+h) := by
  have h1 := combine2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (split4 ha hb hc hd hx) (split4 he hf hg hh hy)
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul,mul_pow] at h2
  rw [mul_assoc ((a+e)*(b+f))]
  exact h2.trans (mul_le_mul
    (combine2 ha hb he hf (Real.sq_sqrt (mul_nonneg ha hb)).le (Real.sq_sqrt (mul_nonneg he hf)).le)
    (combine2 hc hd hg hh (Real.sq_sqrt (mul_nonneg hc hd)).le (Real.sq_sqrt (mul_nonneg hg hh)).le)
    (sq_nonneg _) (by positivity))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def mass (f : ℂ → ℝ) (D : M) := ((nz D).map f).sum
def energy (f : ℂ → ℝ) (D : M) := mass (fun z => (f z)^2) D

theorem energy_nonneg (f : ℂ → ℝ) (D : M) : 0 ≤ energy f D := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
  exact sq_nonneg _

set_option maxHeartbeats 600000 in
theorem spectral (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) (A B C : M) :
    (mass f (A*B*C))^4 ≤ ‖A‖^2 * ‖B‖^2 * ‖C‖^2 * energy f (A*B*C) := by
  suffices ∀ (k : ℕ) (A B C : M), (nz (A*B*C)).card ≤ k →
      (mass f (A*B*C))^4 ≤ ‖A‖^2 * ‖B‖^2 * ‖C‖^2 * energy f (A*B*C) from
    this _ A B C le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A B C hk
    by_cases hz : nz (A*B*C) = 0
    · simp [mass,energy,hz]
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨F,G,H,a,b,c,hd,_,ha,hb,hc,he⟩ := peel A B C z hz
    rw [hd,Multiset.card_add,Multiset.card_singleton] at hk
    have hu := ih (nz (F*G*H)).card (by omega) F G H le_rfl
    have hv : (f z)^4 ≤ ‖a‖^2 * ‖b‖^2 * ‖c‖^2 * (f z)^2 := by
      have hw := pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
      rw [sq_abs,← he,norm_mul,norm_mul,mul_pow,mul_pow] at hw
      rw [← he]
      rw [show (4 : ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    have hh := combine4 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (energy_nonneg _ _) hv hu
    have hmass (g : ℂ → ℝ) : mass g (A*B*C) = g z + mass g (F*G*H) := by
      simp only [mass,hd,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
        Multiset.sum_singleton]
    have hnd := energy_nonneg f (F*G*H)
    rw [hmass,energy,hmass]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) hnd))
    gcongr


theorem sum_nz (D : M) : D.trace = (nz D).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have h := Multiset.filter_add_not (fun z : ℂ => z ≠ 0) D.charpoly.roots
  have he : (D.charpoly.roots.filter fun z => ¬z ≠ 0).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => not_not.mp (Multiset.mem_filter.mp hx).2
  exact ((congrArg Multiset.sum h).symm.trans (by rw [Multiset.sum_add,he,add_zero]; rfl))

theorem square_trace (D : M) :
    (D*D).trace = ((nz D).map (fun z => z^2)).sum := by
  suffices ∀ (k : ℕ) (D : M), (nz D).card ≤ k →
      (D*D).trace = ((nz D).map (fun z => z^2)).sum from this _ D le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D hk
    by_cases hz : nz D = 0
    · simp [trace_square_zero D hz,hz]
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨x,hx,he⟩ := unit_eigen D z hz
    have hd := root_drop D x z (Multiset.mem_filter.mp hz).2 hx he
    rw [hd,Multiset.card_add,Multiset.card_singleton] at hk
    rw [trace_drop D x z hx he,hd,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton,
      ih (nz ((1-x*xᴴ)*D)).card (by omega) _ le_rfl]

theorem energy_formula (f : ℂ → ℝ) (D : M) :
    energy f D = (D*D).trace.re + mass (fun z => (f z)^2 - (z^2).re) D := by
  rw [square_trace,← Complex.reCLM_apply,map_multiset_sum,Multiset.map_map]
  unfold energy mass
  rw [← Multiset.sum_map_add]
  simp

/-- λ ↦ max(0, Re λ) captures all positive real trace. -/
def pos (z : ℂ) : ℝ := max 0 z.re
def defect (z : ℂ) : ℝ := z.im^2 - (max 0 (-z.re))^2

theorem positive_formula (D : M) :
    energy pos D = (D*D).trace.re + mass defect D := by
  rw [energy_formula]
  have hh : (fun z : ℂ => (pos z)^2 - (z^2).re) = defect := by
    funext z
    simp only [pos,defect,pow_two,Complex.mul_re]
    rcases le_total 0 z.re with hz | hz
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz)]; ring
    · rw [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz)]; ring
  rw [hh]

theorem norm_formula (D : M) :
    energy (fun z => ‖z‖) D = (D*D).trace.re + mass (fun z => 2*z.im^2) D := by
  rw [energy_formula]
  have hh : (fun z : ℂ => ‖z‖^2 - (z^2).re) = (fun z => 2*z.im^2) := by
    funext z
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re]
    ring
  rw [hh]

theorem trace_bound (A B C : M) :
    ‖(A*B*C).trace‖^4 ≤ (‖A‖*‖B‖*‖C‖)^2 * energy (fun z => ‖z‖) (A*B*C) := by
  rw [mul_pow,mul_pow,sum_nz]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_multiset_sum_le _) 4).trans
    (spectral _ (fun z => (abs_of_nonneg (norm_nonneg z)).le) A B C)

theorem pos_bound (A B C : M) :
    (max 0 (A*B*C).trace.re)^4 ≤ (‖A‖*‖B‖*‖C‖)^2 * energy pos (A*B*C) := by
  have ht (z) : |pos z| ≤ ‖z‖ := by
    rw [pos,abs_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (Complex.re_le_norm _)
  have he : max 0 (A*B*C).trace.re ≤ mass pos (A*B*C) := by
    rw [sum_nz,← Complex.reCLM_apply,map_multiset_sum]
    refine max_le ?_ (Multiset.sum_map_le_sum_map _ pos fun _ _ => le_max_right _ _)
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_left _ _
  rw [mul_pow,mul_pow]
  exact (pow_le_pow_left₀ (le_max_left _ _) he 4).trans (spectral _ ht A B C)

#print axioms spectral
#print axioms square_trace
#print axioms trace_bound
#print axioms pos_bound
end
end GrowthEigen
