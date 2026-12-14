import GrowthSpillRaw

/-! Discard any chosen sets of singular directions on an entire leg.
The error currency is their largest singular value in each term. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTurn

theorem finite_gap {x m e : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (hs : 2*m ≤ x^3)
    (h : ∀ k : ℝ, 0 < k → x^3 ≤ e + 2*x*(e/k)+(1+k)*m) :
    x^5 ≤ 4*(3*x^2+8*m)*e := by
  let k := x^3/(x^2+4*m)
  have hk : 0 < k := by unfold k; positivity
  have hh : k*(x^2+4*m) = x^3 := div_mul_cancel₀ _ (by positivity)
  have hu : k*m ≤ x^3/4 := by linarith only [hh,mul_nonneg hk.le (sq_nonneg x)]
  have he : x^2*(2*x*(e/k)) = 2*e*(x^2+4*m) := by
    unfold k
    field_simp
  have ha : x^3 ≤ e + 2*x*(e/k) + 3*x^3/4 := by linarith only [h k hk,hu,hs]
  linarith only [he,mul_le_mul_of_nonneg_left ha (sq_nonneg x)]

theorem head_rank (C : M) (S : Finset ι) :
    (tail C S).rank ≤ S.card := by
  have ht (i : ι) : (outer (a C i) (c C i)).rank ≤ 1 := by
    have hu : outer (a C i) (c C i) = (a C i)ᵀ * c C i := by
      ext j k : 1
      simp [outer_entry,Matrix.mul_apply]
    rw [hu]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  exact (rank_sum _ S).trans ((sum_le_sum (fun i _ => ht i)).trans (by simp))

theorem cutoff (C : M) (S : Finset ι) (d : ℝ) (hd : ∀ i ∉ S, sigma C i ≤ d) :
    Small d (unitFactor C - tail C S) := by
  have heq : unitFactor C = tail C Sᶜ + tail C S := by
    rw [tail,tail,Finset.sum_compl_add_sum]
    ext i j : 1
    rw [Matrix.sum_apply]
    exact expansion _ _ _
  rw [heq,add_sub_cancel_right]
  exact tail_cap _ _ _ (fun i hi => hd i (mem_compl.mp hi))

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (S : τ → Finset ι) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (he : ∀ t, ∀ i ∉ S t, sigma (C t) i ≤ d t)
local notation "E" => (∑ t, growth (A t) (B t) (C t) * d t)
local notation "m" => (∑ t, (Finset.card (S t):ℝ))

include hid hd he in
theorem spectral (k : ℝ) (hk : 0 < k) : n^3 ≤ E + 2*n*(E/k) + (1+k)*m := by
  apply (raw A B C hid (fun t => tail (C t) (S t)) d hd
    (fun t => cutoff _ _ _ (he t)) k hk).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum
    fun t _ => Nat.cast_le.mpr (head_rank _ _)) (by positivity))

include hid hd he in
theorem weighted (hn : 0 < n) (hs : 2*m ≤ n^3) :
    n^5 ≤ 4*(3*n^2+8*m)*E :=
  finite_gap hn (by positivity) hs (spectral A B C hid S d hd he)

#print axioms finite_gap
#print axioms head_rank
#print axioms spectral
#print axioms weighted

end
end GrowthSpill
