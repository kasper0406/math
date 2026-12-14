import GrowthChordMoment

/-! A rank-counting test for weighted and normalized product dictionaries. -/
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

def band (spec : τ → ℝ) (a b : ℝ) := univ.filter (fun t => a < spec t ∧ spec t ≤ b)

theorem Moments.window {spec x : τ → ℝ} {d U W : ℝ} (h : Moments spec x d U W)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    d^3 ≤ a*W+U/b+d*(band spec a b).card := by
  let J := band spec a b
  classical
  have hw (i) : spec i*x i ≤ a*x i+spec i^2*x i/b+(if i ∈ J then d else 0) := by
    have hl := mul_nonneg ha (h.mass_nn i)
    have hu := div_nonneg (mul_nonneg (sq_nonneg (spec i)) (h.mass_nn i)) hb.le
    by_cases hj : i ∈ J
    · rw [ite_eq_left hj]
      linarith only [hl,hu,h.cap i]
    rw [ite_eq_right hj,add_zero]
    by_cases hv : spec i ≤ a
    · exact (mul_le_mul_of_nonneg_right hv (h.mass_nn i)).trans (le_add_of_nonneg_right hu)
    have hb' : b ≤ spec i := le_of_not_ge
      (fun hi => hj (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hv,hi⟩))
    refine le_trans ?_ (le_add_of_nonneg_left hl)
    rw [le_div_iff₀ hb]
    have he := mul_le_mul_of_nonneg_left hb' (mul_nonneg (h.nonneg i) (h.mass_nn i))
    linarith only [he]
  have hs := sum_le_sum (s:=univ) (fun i _ => hw i)
  rw [h.first,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm (↑J.card : ℝ)] at hs
  exact hs.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.zero ha)
    (div_le_div_of_nonneg_right h.second hb.le)) le_rfl)

variable [DecidableEq τ]

/-- At all thresholds, force actual positive eigenvalues in a given band. -/
theorem window (hid : ∑ t, term (A t) (B t) (C t) = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    n^3 ≤ a*γ+γ/b+n*(band (eig (frame B C (root A B C))) a b).card :=
  (weighted _ _ _ hid).window ha hb

/-- Excludes a gap around one in the spectrum of the weighted product frame. -/
theorem many (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < n) {G : ℝ} (hG : 0 < G) (hg : γ ≤ G) :
    n^2/2 ≤ (band (eig (frame B C (root A B C))) (n^3/(4*G)) (4*G/n^3)).card := by
  let a := n^3/(4*G)
  let b := 4*G/n^3
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₁ : a*γ ≤ n^3/4 := (mul_le_mul_of_nonneg_left hg ha).trans_eq (by unfold a; field_simp)
  have h₂ : γ/b ≤ n^3/4 := (div_le_div_of_nonneg_right hg hb.le).trans_eq (by unfold b; field_simp)
  apply le_of_mul_le_mul_left _ hn
  change n*(n^2/2) ≤ n*(band _ a b).card
  linarith only [window A B C hid ha hb,h₁,h₂]

/-- A second test uses the unweighted product frame. Zero factors are allowed. -/
theorem unit_window (hid : ∑ t, term (A t) (B t) (C t) = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    n^3 ≤ a*(∑ t, g t^2)+r/b+n*(band (eig (frame B C (fun _ => 1))) a b).card := by
  have h := (moments A B C hid (fun _ => 1) g (fun _ => one_mul _)).window ha hb
  simpa only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using h

/-- In particular, the low nonzero tail of the unweighted product Gram
has dimension at least n²/2, completely independently of growth. -/
theorem unit_many (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) (hr : 0 < r) :
    n^2/2 ≤ (band (eig (frame B C (fun _ => 1))) 0 (2*r/n^3)).card := by
  let b := 2*r/n^3
  have hb : 0 < b := by unfold b; positivity
  have hs : r/b = n^3/2 := by unfold b; field_simp
  have hl := unit_window A B C hid (le_refl 0) hb
  rw [zero_mul,zero_add,hs] at hl
  apply le_of_mul_le_mul_left _ hn
  change n*(n^2/2) ≤ n*(band _ 0 b).card
  linarith only [hl]

#print axioms window
#print axioms many
#print axioms unit_many
end
end GrowthChord
