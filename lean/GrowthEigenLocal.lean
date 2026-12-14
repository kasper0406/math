import GrowthEigen

/-! Spectral concentration and necessary cancellation on the rows
that carry positive trace. No assumption on optimality is used. -/
namespace GrowthEigen
open Matrix GrowthTurn GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "Z" => Matrix ι ι ℂ

def cap (L : ℝ) (z : ℂ) := min L (pos z)
def excess (L : ℝ) (z : ℂ) := max 0 (z.re-L)

theorem mass_nonneg (D : Z) (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ mass f D := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx
  exact hf z

theorem cap_nonneg {L : ℝ} (hL : 0 ≤ L) (z : ℂ) : 0 ≤ cap L z :=
  le_min hL (le_max_left _ _)

theorem cap_energy {L : ℝ} (hL : 0 ≤ L) (D : Z) :
    energy (cap L) D ≤ L * mass (cap L) D := by
  unfold energy mass
  rw [← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun z _ => ?_
  exact (sq _).le.trans (mul_le_mul_of_nonneg_right (min_le_left L _) (cap_nonneg hL z))

theorem cap_split {L : ℝ} (hL : 0 ≤ L) (D : Z) :
    mass pos D = mass (cap L) D + mass (excess L) D := by
  unfold mass
  rw [← Multiset.sum_map_add]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun z _ => ?_
  unfold cap pos excess
  rcases le_total z.re L with h|h
  · rw [min_eq_right (max_le hL h),max_eq_left (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_right (hL.trans h),min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring

theorem cap_cost {L : ℝ} (hL : 0 ≤ L) (A B C : M) :
    (mass (cap L) (lift (A*B*C)))^4 ≤ (‖A‖*‖B‖*‖C‖)^2 *
      (L * mass (cap L) (lift (A*B*C))) := by
  have ht (z) : |cap L z| ≤ ‖z‖ := by
    rw [abs_of_nonneg (cap_nonneg hL z)]
    exact (min_le_right _ _).trans (max_le (norm_nonneg _) (Complex.re_le_norm _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_energy hL _) (sq_nonneg _))
  simpa only [← lift_mul,lift_norm,mul_pow] using spectral _ ht (lift A) (lift B) (lift C)

theorem cubic (x g : τ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hx : ∀ t, 0 ≤ x t) (hg : ∀ t, 0 ≤ g t)
    (h : ∀ t, (x t)^4 ≤ (g t)^2 * (L * x t)) :
    (∑ t, x t)^3 ≤ L * (∑ t, g t)^2 * Fintype.card τ := by
  have hl := aggregate x g (fun t => L * x t) hg (fun t => mul_nonneg hL (hx t)) h
  rw [← Finset.mul_sum] at hl
  rcases (sum_nonneg (s:=univ) (fun t _ => hx t)).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [hl]

variable (A B C : τ → Matrix ι ι 𝕜)

theorem capped {L : ℝ} (hL : 0 ≤ L) :
    (∑ t, mass (cap L) (lift (cycle A B C t)))^3 ≤
      L * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  refine cubic _ _ _ hL (fun t => mass_nonneg _ _ (cap_nonneg hL))
    (fun t => by unfold weights growth; positivity) fun t => ?_
  unfold weights growth cycle
  rw [show ‖A t‖ * ‖B t‖ * ‖C t‖ = ‖B t‖*‖C t‖*‖A t‖ by ring]
  exact cap_cost hL (B t) (C t) (A t)

theorem row_identity (hid : ∑ t, term (A t) (B t) (C t) = 1) (s : τ) :
    ∑ t, crossing A B C s t = RCLike.re (cycle A B C s).trace := by
  unfold crossing cycle
  rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,GrowthTurn.switch A B C hid]

variable [DecidableEq τ]

def rowCancellation (s : τ) := ∑ t ∈ univ.erase s, max 0 (-crossing A B C s t)

def rowCost (s : τ) := rowCancellation A B C s + energy Complex.im (lift (cycle A B C s))

theorem rowCost_nonneg (s : τ) : 0 ≤ rowCost A B C s :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (energy_nonneg _ _)

theorem row_energy (hid : ∑ t, term (A t) (B t) (C t) = 1) (s : τ) :
    energy pos (lift (cycle A B C s)) + energy negReal (lift (cycle A B C s)) +
      mass negReal (lift (cycle A B C s)) ≤
      mass pos (lift (cycle A B C s)) + rowCost A B C s := by
  have hi : RCLike.re (cycle A B C s * cycle A B C s).trace = crossing A B C s s := by
    simp only [cycle,crossing,Matrix.mul_assoc]
  rw [split_energy,hi,split_mass,← row_identity A B C hid,← add_sum_erase _ _ (mem_univ s),
    rowCost,rowCancellation]
  have h : 0 ≤ (∑ t ∈ univ.erase s, crossing A B C s t) +
      (∑ t ∈ univ.erase s, max 0 (-crossing A B C s t)) := by
    rw [← sum_add_distrib]
    exact sum_nonneg fun t _ => by linarith only [le_max_right (0:ℝ) (-crossing A B C s t)]
  linarith only [h]

theorem row_energy_le (hid : ∑ t, term (A t) (B t) (C t) = 1) {s : τ} {L : ℝ}
    (h : rowCost A B C s ≤ (L-1) * mass pos (lift (cycle A B C s))) :
    energy pos (lift (cycle A B C s)) ≤ L * mass pos (lift (cycle A B C s)) := by
  linarith only [h,row_energy A B C hid s,energy_nonneg negReal (lift (cycle A B C s)),
    mass_nonneg (lift (cycle A B C s)) negReal (fun z => le_max_left _ _)]


/-- Keep full positive trace on a chosen set of rows, and cap each
eigenvalue separately on the remaining rows. -/
def selected (J : Finset τ) (L : ℝ) (s : τ) :=
  if s ∈ J then mass pos (lift (cycle A B C s)) else mass (cap L) (lift (cycle A B C s))

omit [Fintype τ] in
theorem selected_nonneg {L : ℝ} (hL : 0 ≤ L) (J : Finset τ) (s : τ) :
    0 ≤ selected A B C J L s := by
  unfold selected
  split
  · exact mass_nonneg _ pos fun _ => le_max_left _ _
  · exact mass_nonneg _ _ (cap_nonneg hL)

theorem selection {L : ℝ} (hL : 0 ≤ L) (J : Finset τ)
    (hj : ∀ t ∈ J, energy pos (lift (cycle A B C t)) ≤ L * mass pos (lift (cycle A B C t))) :
    (∑ t, selected A B C J L t)^3 ≤ L * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  refine cubic _ _ _ hL (selected_nonneg A B C hL J)
    (fun t => by unfold weights growth; positivity) fun t => ?_
  unfold weights growth selected cycle
  rw [show ‖A t‖ * ‖B t‖ * ‖C t‖ = ‖B t‖*‖C t‖*‖A t‖ by ring]
  split
  · next ht =>
    exact (signed_mass_estimate (B t) (C t) (A t)).trans
      (mul_le_mul_of_nonneg_left (hj t ht) (sq_nonneg _))
  · exact cap_cost hL (B t) (C t) (A t)

theorem subset {L : ℝ} (hL : 0 ≤ L) (J : Finset τ)
    (hj : ∀ t ∈ J, energy pos (lift (cycle A B C t)) ≤ L * mass pos (lift (cycle A B C t))) :
    (∑ t ∈ J, mass pos (lift (cycle A B C t)))^3 ≤
      L * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mass_nonneg _ pos (fun _ => le_max_left _ _)) ?_ 3) (selection A B C hL J hj)
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=J)
    (fun t => selected_nonneg A B C hL J t))
  exact le_of_eq (sum_congr rfl fun t ht => by simp [selected,ht])

def cheap (L : ℝ) : Finset τ :=
  univ.filter (fun t => rowCost A B C t ≤ (L-1) * mass pos (lift (cycle A B C t)))

def costlyExcess (L : ℝ) :=
  ∑ t ∈ univ.filter (fun t => (L-1) * mass pos (lift (cycle A B C t)) < rowCost A B C t),
    mass (excess L) (lift (cycle A B C t))

theorem cheap_subset (hid : ∑ t, term (A t) (B t) (C t) = 1) {L : ℝ} (hL : 0 ≤ L) :
    (∑ t ∈ cheap A B C L, mass pos (lift (cycle A B C t)))^3 ≤
      L * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  apply subset A B C hL
  intro t ht
  exact row_energy_le A B C hid (mem_filter.mp ht).2

theorem selected_eq (hid : ∑ t, term (A t) (B t) (C t) = 1) {L : ℝ} (hL : 0 ≤ L) :
    (∑ t, selected A B C (cheap A B C L) L t) =
      (Fintype.card ι : ℝ)^3 + negMass A B C - costlyExcess A B C L := by
  rw [← sum_mass A B C hid,costlyExcess,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [selected,cheap,mem_filter,mem_univ,true_and]
  split
  · next ht => simp [not_lt.mpr ht]
  · next ht => simp [lt_of_not_ge ht]; rw [cap_split hL,add_sub_cancel_right]

/-- At small growth and product count, the positive trace must concentrate
simultaneously on eigenvalues above L and rows paying a large cancellation
or imaginary energy cost. This excludes concentrating all the obstruction
on terms with negligible positive real spectral mass. -/
theorem localized (hid : ∑ t, term (A t) (B t) (C t) = 1) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ (Fintype.card ι : ℝ)^3 + negMass A B C - costlyExcess A B C L ∧
    ((Fintype.card ι : ℝ)^3 + negMass A B C - costlyExcess A B C L)^3 ≤
      L * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  rw [← selected_eq A B C hid hL]
  refine ⟨sum_nonneg fun t _ => selected_nonneg A B C hL _ _,selection A B C hL _ ?_⟩
  intro t ht
  exact row_energy_le A B C hid (mem_filter.mp ht).2

#print axioms capped
#print axioms row_energy
#print axioms selection
#print axioms subset
#print axioms cheap_subset
#print axioms localized
end
end GrowthEigen
