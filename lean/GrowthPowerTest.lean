import GrowthFejer
import GrowthEigenLocal
import GrowthEigenPower
import GrowthMomentFrame

/-! A finite list of ordinary power traces detects large cyclic spectra.
Joint exceptions to the trace and row tests must carry large weight. -/
namespace GrowthEigen
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section

open GrowthTurn GrowthExact GrowthDual GrowthRepair

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)

/-- Only real parts are used, even for complex multiplication.
Indices k = 0,...,12 n − 1 test powers k + 1. -/
def PowerTest (D : M) (b : ℝ) : Prop :=
  ∀ k < 12*Fintype.card ι, RCLike.re (D^(k+1)).trace ≤ n*b^(k+1)

theorem moment_lift (D : M) (k : ℕ) :
    moment (nz (lift D)) k = RCLike.re (D^(k+1)).trace := by
  have he : lift (D^(k+1)) = (lift D)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ D (k+1),lift_mul,ih,← pow_succ]
  have hu : RCLike.re (D^(k+1)).trace = (lift (D^(k+1))).trace.re := by
    rw [lift_trace]
    rfl
  rw [hu,he,trace_power,← Complex.reCLM_apply,map_multiset_sum,Multiset.map_map]
  rfl

theorem PowerTest.radius {D : M} {b : ℝ} (h : PowerTest D b) (hb : 0 ≤ b) :
    ∀ z ∈ nz (lift D), ‖z‖ ≤ 2*b := by
  have hn : (nz (lift D)).card ≤ Fintype.card ι := by
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    simpa only [charpoly_natDegree_eq_dim] using Polynomial.card_roots' (lift D).charpoly
  apply moment_radius hn hb
  intro k hk
  rw [moment_lift]
  exact h k hk

theorem PowerTest.energy_bound {D : M} {b : ℝ} (h : PowerTest D b) (hb : 0 ≤ b) :
    energy pos (lift D) ≤ 2*b * mass pos (lift D) := by
  unfold energy mass
  rw [← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (max_le (by positivity) ((Complex.re_le_norm z).trans (h.radius hb z hz)))
    (le_max_left _ _)

variable (A B C : τ → Matrix ι ι 𝕜)

theorem power_penalty (hid : ∑ t, term (A t) (B t) (C t) = 1) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ t, PowerTest (cycle A B C t) b) :
    n^9 ≤ 2*b * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  classical
  have h := subset A B C (by positivity : 0 ≤ 2*b) univ
    (fun t _ => (ht t).energy_bound hb)
  rw [sum_mass A B C hid] at h
  exact (show n^9 = (n^3)^3 by ring).le.trans
    ((pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (a:=n^3) (negMass_nonneg A B C)) 3).trans h)

variable [DecidableEq τ]

/-- Terms whose positive-part spectral second moment exceeds 2 b times
the corresponding first moment. -/
def outliers (b : ℝ) :=
  univ.filter (fun t => 2*b * mass pos (lift (cycle A B C t)) <
    energy pos (lift (cycle A B C t)))

theorem joint_weight (hid : ∑ t, term (A t) (B t) (C t) = 1) {b : ℝ} (hb : 0 ≤ b)
    (J : Finset τ) (hp : ∀ t ∉ J, energy pos (lift (cycle A B C t)) ≤
      2*b * mass pos (lift (cycle A B C t))) :
    (max 0 (n^3 - ∑ t ∈ J, weights A B C t))^3 ≤
      2*b * (∑ t, weights A B C t)^2 * Fintype.card τ := by
  refine le_trans ?_ (subset A B C (by positivity : 0 ≤ 2*b) (univ \ J) ?_)
  · apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le (sum_nonneg fun t _ => mass_nonneg _ pos fun _ => le_max_left _ _)
    have h₁ : ∑ t, RCLike.re (term (A t) (B t) (C t)).trace = n^3 := by
      rw [← map_sum,← Matrix.trace_sum,hid,trace_one,RCLike.natCast_re,
        Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
      ring
    rw [sub_le_iff_le_add,← h₁,← sum_sdiff (subset_univ J)]
    refine add_le_add (sum_le_sum fun t _ => ?_) (sum_le_sum fun t _ => GrowthCut.tri _ _ _)
    rw [split_mass,term_trace,trace_mul_comm]
    exact le_add_of_nonneg_right (mass_nonneg _ negReal fun _ => le_max_left _ _)
  · intro t ht
    exact hp t (mem_sdiff.mp ht).2

theorem outlier_tests (hid : ∑ t, term (A t) (B t) (C t) = 1) {b : ℝ} (hb : 0 ≤ b)
    {t : τ} (ht : t ∈ outliers A B C b) :
    (∃ z ∈ nz (lift (cycle A B C t)), 2*b < z.re) ∧
    (∃ k < 12*Fintype.card ι, n*b^(k+1) < RCLike.re ((cycle A B C t)^(k+1)).trace) ∧
    (2*b-1)*mass pos (lift (cycle A B C t)) < rowCost A B C t := by
  have he := not_le.mpr (mem_filter.mp ht).2
  refine ⟨?_,?_,lt_of_not_ge (fun h => he (row_energy_le A B C hid h))⟩
  · by_contra! h
    apply he
    unfold energy mass
    rw [← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (max_le (by positivity) (h z hz)) (le_max_left _ _)
  · by_contra! h
    exact he (PowerTest.energy_bound h hb)

theorem outlier_weight (hid : ∑ t, term (A t) (B t) (C t) = 1) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : 16*b * (∑ t, weights A B C t)^2 * Fintype.card τ < n^9) :
    n^3/2 < ∑ t ∈ outliers A B C b, weights A B C t := by
  have h := joint_weight A B C hid hb (outliers A B C b)
    (fun t ht => le_of_not_gt fun hu => ht (mem_filter.mpr ⟨mem_univ t,hu⟩))
  by_contra! h'
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ n^3/2)
    ((by linarith only [h'] : n^3/2 ≤ n^3 - ∑ t ∈ outliers A B C b, weights A B C t).trans
      (le_max_right 0 _)) 3
  linarith only [hu,h,hsmall]

/-- Jointly price-efficient formulas with small growth and count must have
many distinct terms simultaneously failing the two tests. -/
theorem outlier_count {β ε b : ℝ} (h : Efficient β ε A B C) (hb : 0 ≤ b)
    (hsmall : 16*b * (∑ t, weights A B C t)^2 * Fintype.card τ < n^9) :
    n^6 < 4 * (outliers A B C b).card * energyCap A B C β ε := by
  let J := outliers A B C b
  let g := weights A B C
  have h₁ : ∑ t ∈ J, g t ^ 2 ≤ energyCap A B C β ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _))
      (weight_energy A B C h)
  have hc : (∑ t ∈ J, g t)^2 ≤ J.card * ∑ t ∈ J, g t^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) g
  have hu : (n^3/2)^2 < J.card * energyCap A B C β ε :=
    (pow_lt_pow_left₀ (outlier_weight A B C h.1 hb hsmall) (by positivity) (by decide : 2 ≠ 0)).trans_le
      (hc.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  change n^6 < 4*J.card * energyCap A B C β ε
  linarith only [hu]

end
end GrowthEigen
