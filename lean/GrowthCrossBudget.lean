import GrowthCrossCost

/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

variable [DecidableEq τ]

theorem energy_nn : 0 ≤ energy A B C P Q :=
  sum_nonneg fun t _ => mul_nonneg (by unfold growth; positivity) (row_nn _ _ _ _ _ t)

/-- All edges in this matching are the original, fully fixed signed edges. -/
theorem matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 < c)
    (hd : 1+3*u*k ≤ d) (hg : (∑ t, g t) ≤ k*(n^2/8))
    (hpos : 0 ≤ 5*n^3/8 - d*r - c*(∑ t, g t)) (m : ℕ) :
    let P := low A B C k
    let Q := low B C A k
    let R := low C A B k
    2*(m:ℝ)*(k*(8*d^2*(∑ t, g t)+2*k*energy A B C P Q)) <
      (c*(d-1-3*u*k)*(5*n^3/8 - d*r - c*(∑ t, g t)))^2 →
      Pairs (strong A B C P Q R c d u) m := by
  intro P Q R hm
  obtain ⟨hp,htp,_,hA⟩ := low_spec A B C hk hg
  obtain ⟨hq,htq,_,hB⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨hr,htr,hC,_⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  have ht : 5*n^3/8 ≤ score A B C P Q R := by
    refine le_trans ?_ (retain A B C _ _ _ hid hp hq hr)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr]) (by positivity)
  have h₁ := energy_nn A B C P Q
  have h₂ : 0 ≤ ∑ t, g t := sum_nonneg fun t _ => by unfold growth; positivity
  refine matching_of_cover _ ?_ ?_ m hm
  · positivity
  intro J hJ
  have h₃ : 0 ≤ c*(d-1-3*u*k) := mul_nonneg hc.le (by linarith only [hd])
  have h₄ : 5*n^3/8 - d*r - c*(∑ t, g t) ≤ score A B C P Q R - d*r - c*(∑ t, g t) :=
    sub_le_sub (sub_le_sub ht le_rfl) le_rfl
  exact (pow_le_pow_left₀ (mul_nonneg h₃ hpos) (mul_le_mul_of_nonneg_left h₄ h₃) 2).trans
    (cost A B C P Q R hid hp hq hr hk.le hu hc hd hA hB hC (hpos.trans h₄) J hJ)

/-- Budget with the same thresholds as GrowthChain.low_budget. -/
theorem budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G : ℝ} (hG : 0 < G) (hg : (∑ t, g t) ≤ G) (hr : 0 < r)
    (hs : 32*r ≤ n^3) (m : ℕ) :
    let k := 8*G/n^2
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*k)
    let P := low A B C k
    let Q := low B C A k
    let R := low C A B k
    2097152*m*G^4*(n^8+512*r^2*energy A B C P Q) < n^22 →
      Pairs (strong A B C P Q R c d u) m := by
  intro k c d u P Q R hm
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 2 ≤ d := by
    unfold d
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith only [hd]) (by positivity)
  have he : 3*u*k = (d-1)/2 := by unfold u; field_simp; ring
  have hg' : (∑ t, g t) ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  have h₁ : c*(∑ t, g t) ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg hc.le).trans_eq (by unfold c; field_simp)
  have h₂ : d*r = n^3/16 := by unfold d; field_simp
  have h₃ : n^3/2 ≤ 5*n^3/8 - d*r - c*(∑ t, g t) := by linarith only [h₁,h₂]
  refine matching A B C hid hk hu hc (by linarith only [he,hd]) hg'
    ((by positivity : 0 ≤ n^3/2).trans h₃) m ?_
  have h₄ : 2*(m:ℝ)*(k*(8*d^2*G+2*k*energy A B C P Q)) <
      (c*(d/4)*(n^3/2))^2 := by
    unfold k c d
    field_simp
    linarith only [hm]
  have h₅ : d/4 ≤ d-1-3*u*k := by linarith only [hd,he]
  refine lt_of_le_of_lt ?_ (h₄.trans_le ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl) hk.le) (by positivity)
  have hd₀ : 0 ≤ d/4 := by linarith only [hd]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left h₅ hc.le)
    h₃ (by positivity) (mul_nonneg hc.le (hd₀.trans h₅))) _

#print axioms matching
#print axioms budget
end
end GrowthCross
