import GrowthChordFrame

/-! Leverage cap and simultaneous zeroth, first and second moment tests. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset GrowthSpreadNext GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "γ" => (∑ t, g t)

variable [DecidableEq τ]

structure Moments (spec x : τ → ℝ) (d U W : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ spec i
  mass_nn : ∀ i, 0 ≤ x i
  cap : ∀ i, spec i * x i ≤ d
  first : ∑ i, spec i * x i = d^3
  second : ∑ i, spec i^2 * x i ≤ U
  zero : ∑ i, x i ≤ W

theorem moments (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (u w : τ → ℝ) (hu : ∀ t, u t*w t=g t) :
    let Y := frame B C u
    Moments (eig Y) (mass Y (rows A w)) n (∑ t, u t^2) (∑ t, w t^2) := by
  intro Y
  have he : Y * rows A w = target ι 𝕜 := exact_frame A B C u w hid hu
  have hid' : (Y * rows A w)ᴴ * (Y * rows A w) = (n:𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) := by
    rw [he,target_gram]
  refine ⟨eig_nn _,mass_nn _ _,leverage _ _ hid' (by positivity),?_,?_,?_⟩
  · rw [first_sum _ _ hid',Fintype.card_prod,Nat.cast_mul]
    ring
  · rw [square_sum,he]
    exact response_bound _ _ _
  · rw [mass_sum]
    exact rows_bound _ _

def root (t : τ) := Real.sqrt (g t)

theorem weighted (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    let Y := frame B C (root A B C)
    Moments (eig Y) (mass Y (rows A (root A B C))) n γ γ := by
  have hh (t) : root A B C t^2 = growth (A t) (B t) (C t) :=
    Real.sq_sqrt (by unfold growth; positivity)
  have he := moments A B C hid (root A B C) (root A B C) (fun t => by rw [← sq,hh])
  simpa only [hh] using he

omit [DecidableEq τ] in
theorem Moments.distortion {spec x : τ → ℝ} {d U W : ℝ} (h : Moments spec x d U W) :
    (∑ i, (spec i - 1)^2 * x i) ≤ U+W-2*d^3 := by
  have he : ∑ i, (spec i - 1)^2 * x i = ∑ i, (spec i^2 * x i + x i - 2*(spec i * x i)) := by
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,h.first]
  exact sub_le_sub (add_le_add h.second h.zero) le_rfl

def responseSum (spec : τ → ℝ) (h : ℝ) := ∑ i, spec i / (h + spec i^2)

omit [DecidableEq τ] in
theorem Moments.response {spec x : τ → ℝ} {d U W : ℝ} (h : Moments spec x d U W)
    (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    d^5 ≤ (U+b*W) * responseSum spec b := by
  have hy (i) : 0 ≤ d*(spec i/(b+spec i^2)) :=
    mul_nonneg hd.le (div_nonneg (h.nonneg _) (by positivity))
  have hs : (∑ i, spec i * x i)^2 ≤
      (∑ i, (b+spec i^2)*x i) * ∑ i, d*(spec i/(b+spec i^2)) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ =>
      mul_nonneg (by positivity) (h.mass_nn i)) (fun i _ => hy i) ?_
    intro i _
    have hl := mul_le_mul_of_nonneg_right (h.cap i) (mul_nonneg (h.nonneg i) (h.mass_nn i))
    have hv : 0 < b+spec i^2 := by positivity
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl hv.le,hl]
  have hu : ∑ i, (b+spec i^2)*x i ≤ U+b*W := by
    simp only [add_mul,sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left h.zero hb.le,h.second]
  have he := hs.trans (mul_le_mul_of_nonneg_right hu (sum_nonneg fun i _ => hy i))
  rw [h.first,← mul_sum] at he
  apply le_of_mul_le_mul_left _ hd
  unfold responseSum
  linarith only [he]

#print axioms moments
#print axioms weighted
#print axioms Moments.response
end
end GrowthChord
