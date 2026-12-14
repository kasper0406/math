import GrowthChordPolar

/-! A necessary interior window in the unweighted product Gram spectrum. -/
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

/-- Squared singular values of the matrix with columns B̂ ⊗ Ĉ. -/
def raw := eig (frame B C (fun _ => 1))

theorem polar (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    let Y := frame B C (fun _ => 1)
    ∑ i, Real.sqrt (raw B C i) * mass Y (rows A g) i ≤ Real.sqrt n * γ := by
  intro Y
  have he : Y * rows A g = target ι 𝕜 := exact_frame A B C (fun _ => 1) g hid (fun _ => one_mul _)
  have hid' : (Y * rows A g)ᴴ * (Y * rows A g) = (n:𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) := by
    rw [he,target_gram]
  refine half_bound Y (rows A g) (by positivity) hid' g (fun _ => by unfold growth; positivity) ?_
  intro t
  simp only [rows,of_apply,Fintype.sum_prod_type,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,
    ← mul_sum,← rowSquare]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (unit_le _))

omit [DecidableEq τ] in
theorem Moments.sqrt_window {spec x : τ → ℝ} {d U W G : ℝ} (h : Moments spec x d U W)
    (hg : ∑ i, Real.sqrt (spec i)*x i ≤ G)
    {a b : ℝ} (hb : 0 < b) :
    d^3 ≤ Real.sqrt a * G+U/b+d*(band spec a b).card := by
  let J := band spec a b
  classical
  have hw (i) : spec i*x i ≤ Real.sqrt a*(Real.sqrt (spec i)*x i)+spec i^2*x i/b+
      (if i ∈ J then d else 0) := by
    have hl := mul_nonneg (Real.sqrt_nonneg a) (mul_nonneg (Real.sqrt_nonneg (spec i)) (h.mass_nn i))
    have hu := div_nonneg (mul_nonneg (sq_nonneg (spec i)) (h.mass_nn i)) hb.le
    by_cases hj : i ∈ J
    · rw [ite_eq_left hj]
      linarith only [hl,hu,h.cap i]
    rw [ite_eq_right hj,add_zero]
    by_cases hv : spec i ≤ a
    · have h₀ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv)
        (mul_nonneg (Real.sqrt_nonneg (spec i)) (h.mass_nn i))
      rw [← mul_assoc,Real.mul_self_sqrt (h.nonneg i)] at h₀
      exact h₀.trans (le_add_of_nonneg_right hu)
    have hb' : b ≤ spec i := le_of_not_ge
      (fun hi => hj (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hv,hi⟩))
    refine le_trans ?_ (le_add_of_nonneg_left hl)
    rw [le_div_iff₀ hb]
    have he := mul_le_mul_of_nonneg_left hb' (mul_nonneg (h.nonneg i) (h.mass_nn i))
    linarith only [he]
  have hs := sum_le_sum (s:=univ) (fun i _ => hw i)
  rw [h.first,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm (↑J.card : ℝ)] at hs
  exact hs.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right h.second hb.le)) le_rfl)

/-- A finite unconditional tradeoff with no unknown coefficient scales in the Gram test. -/
theorem gap (hid : ∑ t, term (A t) (B t) (C t) = 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    n^3 ≤ Real.sqrt (a*n) * γ + r/b + n*(band (raw B C) a b).card := by
  have hm := moments A B C hid (fun _ => 1) g (fun _ => one_mul _)
  have h := Moments.sqrt_window hm (polar _ _ _ hid) (a:=a) hb
  simpa only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,raw,
    Real.sqrt_mul' a (show 0 ≤ n by positivity),mul_assoc] using h

/-- Underpopulation at or above the two threshold scales forces a polynomial increase. -/
theorem gap_penalty (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) (hr : 0 < r)
    {a : ℝ} (ha : 0 ≤ a)
    (hf : ((band (raw B C) a (4*r/n^3)).card : ℝ) ≤ n^2/2) :
    n^5 ≤ 16*a*γ^2 := by
  let b := 4*r/n^3
  have hb : 0 < b := by unfold b; positivity
  have hs : r/b = n^3/4 := by unfold b; field_simp
  have h₀ := gap A B C hid a hb
  rw [hs] at h₀
  have h : n^3/4 ≤ Real.sqrt (a*n)*γ := by
    linarith only [h₀,mul_le_mul_of_nonneg_left hf hn.le]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh]

theorem interior (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < n) (hr : 0 < r) {G : ℝ} (hG : 0 < G) (hg : γ ≤ G) :
    n^2/2 < (band (raw B C) (n^5/(32*G^2)) (4*r/n^3)).card := by
  by_contra! h
  have hh := gap_penalty _ _ _ hid hn hr (by positivity) h
  have hs : 0 ≤ γ := sum_nonneg fun t _ => by unfold growth; positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hg 2) (by positivity))
  field_simp at ht
  linarith only [ht,show 0 < n^5 by positivity]

#print axioms polar
#print axioms gap
#print axioms gap_penalty
#print axioms interior
end
end GrowthChord
