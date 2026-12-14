import GrowthEigenBound

/-! Spectral obstructions for exact bilinear matrix multiplication,
including nonnormal products over either the real or complex field. -/
namespace GrowthEigen
open Matrix GrowthTurn GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜

def embed : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z,RCLike.im z⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp [RCLike.mul_re,RCLike.mul_im]

theorem embed_norm (z : 𝕜) : ‖embed z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,RCLike.norm_sq_eq_def]
  rfl

def lift (D : M) := D.map embed

omit [DecidableEq ι] in
theorem lift_mul (A B : M) : lift (A*B) = lift A * lift B := Matrix.map_mul

omit [DecidableEq ι] in
theorem lift_trace (D : M) : (lift D).trace = embed D.trace :=
  (AddMonoidHom.map_trace _ _).symm

theorem lift_norm (D : M) : ‖lift D‖ = ‖D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare,lift,Matrix.map_apply,embed_norm]

theorem trace_estimate (A B C : M) :
    ‖(A*B*C).trace‖^4 ≤ (‖A‖*‖B‖*‖C‖)^2 * energy (fun z => ‖z‖) (lift (A*B*C)) := by
  simpa only [← lift_mul,lift_trace,embed_norm,lift_norm] using
    trace_bound (lift A) (lift B) (lift C)

theorem signed_mass_estimate (A B C : M) :
    (mass pos (lift (A*B*C)))^4 ≤ (‖A‖*‖B‖*‖C‖)^2 * energy pos (lift (A*B*C)) := by
  have ht (z) : |pos z| ≤ ‖z‖ := by
    rw [pos,abs_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (Complex.re_le_norm _)
  simpa only [← lift_mul,lift_norm,mul_pow] using spectral pos ht (lift A) (lift B) (lift C)

theorem aggregate (x g e : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (he : ∀ t, 0 ≤ e t)
    (hx : ∀ t, (x t)^4 ≤ (g t)^2 * e t) :
    (∑ t, x t)^4 ≤ (∑ t, g t)^2 * ((∑ t, e t) * Fintype.card τ) := by
  suffices ∀ S : Finset τ, (∑ t ∈ S, x t)^4 ≤
        (∑ t ∈ S, g t)*(∑ t ∈ S, g t)*(∑ t ∈ S, e t)*(∑ _ ∈ S, (1:ℝ)) from by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,sq,mul_assoc] using this univ
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S hs ih =>
    simp only [sum_insert hs]
    have hn := sum_nonneg (s:=S) (fun u _ => hg u)
    exact combine4 (hg t) (hg t) (he t) zero_le_one hn hn
      (sum_nonneg (fun u _ => he u)) (by positivity)
      (by simpa only [mul_one,sq] using hx t) ih

def negReal (z : ℂ) : ℝ := max 0 (-z.re)

theorem split_mass (D : M) :
    mass pos (lift D) = RCLike.re D.trace + mass negReal (lift D) := by
  have h : RCLike.re D.trace = ((lift D).trace).re := by rw [lift_trace]; rfl
  rw [h,sum_nz,← Complex.reCLM_apply,map_multiset_sum,mass,mass,← Multiset.sum_map_add]
  have hw : (fun z => Complex.reCLM z + negReal z) = pos := by
    funext z
    simp only [pos,negReal,Complex.reCLM_apply]
    rcases le_total 0 z.re with hz | hz
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz),add_zero]
    · rw [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz),add_neg_cancel]
  rw [hw]

theorem split_energy (D : M) :
    energy pos (lift D) = RCLike.re (D*D).trace +
      (energy Complex.im (lift D) - energy negReal (lift D)) := by
  have h : RCLike.re (D*D).trace = ((lift D)*(lift D)).trace.re := by
    rw [← lift_mul,lift_trace]; rfl
  rw [h,positive_formula]
  unfold energy mass
  unfold defect negReal
  rw [Multiset.sum_map_sub]


variable (A B C : τ → Matrix ι ι 𝕜)
def negMass := ∑ t, mass negReal (lift (cycle A B C t))
def negEnergy := ∑ t, energy negReal (lift (cycle A B C t))
def imEnergy := ∑ t, energy Complex.im (lift (cycle A B C t))

theorem negMass_nonneg : 0 ≤ negMass A B C := by
  apply sum_nonneg
  intro t _
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx
  exact le_max_left _ _

theorem sum_mass (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, mass pos (lift (cycle A B C t)) = (Fintype.card ι : ℝ)^3 + negMass A B C := by
  simp only [split_mass,sum_add_distrib,negMass]
  congr 1
  have he (t : τ) : (cycle A B C t).trace = (term (A t) (B t) (C t)).trace := by
    rw [cycle,term_trace,trace_mul_comm]
  simp only [he,← map_sum,← Matrix.trace_sum,hid,trace_one,RCLike.natCast_re]
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  ring

theorem sum_energy :
    ∑ t, energy pos (lift (cycle A B C t)) =
      (∑ t, crossing A B C t t) + imEnergy A B C - negEnergy A B C := by
  simp only [split_energy,sum_add_distrib,sum_sub_distrib,imEnergy,negEnergy,cycle,crossing,
    Matrix.mul_assoc,add_sub_assoc]

/-- Joint lower bound with the exact diagonal crossing sum, before
any cancellation bound is taken. -/
theorem crossing_tradeoff (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ((Fintype.card ι : ℝ)^3 + negMass A B C)^4 ≤ (∑ t, weights A B C t)^2 *
      (((∑ t, crossing A B C t t) + imEnergy A B C - negEnergy A B C) * Fintype.card τ) := by
  rw [← sum_mass A B C hid,← sum_energy]
  refine aggregate _ _ _ (fun t => by unfold weights growth; positivity)
    (fun t => energy_nonneg _ _) fun t => ?_
  unfold weights growth cycle
  rw [show ‖A t‖ * ‖B t‖ * ‖C t‖ = ‖B t‖*‖C t‖*‖A t‖ by ring]
  exact signed_mass_estimate (B t) (C t) (A t)

variable [DecidableEq τ]

/-- Retain the signed excess of the negative real eigenvalue parts on
both sides of the inequality. No diagonalizability hypothesis is needed. -/
theorem signed_tradeoff (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ((Fintype.card ι : ℝ)^3 + negMass A B C)^4 ≤ (∑ t, weights A B C t)^2 *
      (((Fintype.card ι : ℝ)^3 + cancellation A B C + imEnergy A B C -
        negEnergy A B C) * Fintype.card τ) := by
  have hd : (∑ t, crossing A B C t t) ≤ (Fintype.card ι : ℝ)^3 + cancellation A B C := by
    rw [← cross_total A B C hid,cancellation,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← add_sum_erase _ _ (mem_univ s),add_assoc,← sum_add_distrib]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun t _ => by linarith only [le_max_right (0:ℝ) (-crossing A B C s t)]
  refine (crossing_tradeoff A B C hid).trans ?_
  gcongr

theorem tradeoff (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Fintype.card ι : ℝ)^12 ≤ (∑ t, weights A B C t)^2 *
      (((Fintype.card ι : ℝ)^3 + cancellation A B C + imEnergy A B C) * Fintype.card τ) := by
  have hu : 0 ≤ negEnergy A B C := sum_nonneg fun t _ => energy_nonneg _ _
  have hx := pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (a:=(Fintype.card ι : ℝ)^3) (negMass_nonneg A B C)) 4
  rw [← pow_mul] at hx
  refine (hx.trans (signed_tradeoff A B C hid)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_self _ hu) (by positivity)) (sq_nonneg _)

theorem real_spectrum (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : ∀ t, ∀ z ∈ (lift (cycle A B C t)).charpoly.roots, z.im = 0) :
    (Fintype.card ι : ℝ)^12 ≤ (∑ t, weights A B C t)^2 *
      (((Fintype.card ι : ℝ)^3 + cancellation A B C) * Fintype.card τ) := by
  have hi : imEnergy A B C = 0 := by
    apply sum_eq_zero
    intro t _
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    change z.im^2 = 0
    rw [hr t z (Multiset.mem_filter.mp hz).1]
    norm_num
  simpa only [hi,add_zero] using tradeoff A B C hid

/-- A nonnegative crossing pattern and real cycle spectra suffice,
even when the cyclic products are nonnormal. -/
theorem penalty (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : ∀ t, ∀ z ∈ (lift (cycle A B C t)).charpoly.roots, z.im = 0)
    (hc : ∀ s t, s ≠ t → 0 ≤ crossing A B C s t) :
    (Fintype.card ι : ℝ)^9 ≤ (∑ t, weights A B C t)^2 * Fintype.card τ := by
  have hz : cancellation A B C = 0 := by
    refine sum_eq_zero fun s _ => sum_eq_zero fun t ht => ?_
    exact max_eq_left (neg_nonpos.mpr (hc s t (mem_erase.mp ht).1.symm))
  have he := real_spectrum A B C hid hr
  rw [hz,add_zero] at he
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  linarith only [he]

#print axioms trace_estimate
#print axioms crossing_tradeoff
#print axioms signed_tradeoff
#print axioms tradeoff
#print axioms real_spectrum
#print axioms penalty
end
end GrowthEigen
