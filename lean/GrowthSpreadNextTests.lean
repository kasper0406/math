import GrowthSpreadNext

/-! Spectral and crossing tests on a one-leg compression. The threshold
for the relative trace is measured against the original growth weight. -/
namespace GrowthSpreadNext
open Matrix GrowthTurn GrowthExact GrowthDual GrowthEigen Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (A B C : τ → Matrix ι ι 𝕜) (P : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "n" => (Fintype.card ι : ℝ)
local notation "R" => (Fintype.card τ : ℝ)
local notation "γ" => (∑ t, weights A B C t)
local notation "X" => projected A P
local notation "D" => cycle (projected A P) B C

def witnesses (b c d : ℝ) : Finset τ :=
  (outliers X B C b).filter (fun t => d + c*weights A B C t < RCLike.re (D t).trace)

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)
include hid

theorem row_upper (hi : P*P=P) (s : τ) :
    energy pos (lift (D s)) ≤ mass pos (lift (D s)) + rowCost X B C s := by
  have he : RCLike.re (D s * D s).trace = crossing X B C s s := by
    simp only [cycle,crossing,Matrix.mul_assoc]
  rw [split_energy,he,split_mass,← row A B C P hid hi,← add_sum_erase _ _ (mem_univ s),
    rowCost,rowCancellation]
  have h : 0 ≤ (∑ t ∈ univ.erase s, crossing X B C s t) +
      (∑ t ∈ univ.erase s, max 0 (-crossing X B C s t)) := by
    rw [← sum_add_distrib]
    exact sum_nonneg fun t _ => by linarith only [le_max_right (0:ℝ) (-crossing X B C s t)]
  linarith only [h, energy_nonneg negReal (lift (D s)),
    mass_nonneg (lift (D s)) negReal (fun z => le_max_left _ _)]

theorem tests (hi : P*P=P) {b c d : ℝ} (hb : 0 ≤ b)
    {t : τ} (ht : t ∈ witnesses A B C P b c d) :
    d + c*weights A B C t < RCLike.re (D t).trace ∧
    (∃ z ∈ nz (lift (D t)), 2*b < z.re) ∧
    (∃ k < 12*Fintype.card ι, n*b^(k+1) < RCLike.re ((D t)^(k+1)).trace) ∧
    (2*b-1)*mass pos (lift (D t)) < rowCost X B C t := by
  obtain ⟨hu,hh⟩ := mem_filter.mp ht
  have he := (mem_filter.mp hu).2
  refine ⟨hh,?_,?_,?_⟩
  · by_contra! h
    apply not_le.mpr he
    unfold energy GrowthEigen.mass
    rw [← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (max_le (by positivity) (h z hz)) (le_max_left _ _)
  · by_contra! h
    exact (not_le.mpr he) (PowerTest.energy_bound h hb)
  · linarith only [he,row_upper A B C P hid hi t]

omit hid in
theorem nonoutlier_trace (ha : Pᴴ=P) (hi : P*P=P) (b : ℝ) (hb : 0 ≤ b)
    (hs : 1024*b*γ^2*R ≤ n^9) :
    ∑ t ∈ univ \ outliers X B C b, RCLike.re (D t).trace ≤ n^3/8 := by
  have hp (t) (ht : t ∈ univ \ outliers X B C b) :
      energy pos (lift (D t)) ≤ 2*b * mass pos (lift (D t)) :=
    le_of_not_gt fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ t,h⟩)
  have he := GrowthEigen.subset X B C (by positivity : 0 ≤ 2*b) _ hp
  have hw : (∑ t, weights X B C t)^2 ≤ γ^2 :=
    pow_le_pow_left₀ (sum_nonneg fun t _ => weights_nonneg _ _ _ _)
      (sum_le_sum fun t _ => weight_le A B C P ha hi t) 2
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*b)) (Nat.cast_nonneg _))
  have hl : ∑ t ∈ univ \ outliers X B C b, mass pos (lift (D t)) ≤ n^3/8 := by
    by_contra! hc
    have hh := pow_lt_pow_left₀ hc (by positivity) (by decide : 3 ≠ 0)
    linarith only [hh,hu,hs]
  refine le_trans (sum_le_sum fun t _ => ?_) hl
  rw [split_mass]
  exact le_add_of_nonneg_right (mass_nonneg _ negReal (fun _ => le_max_left _ _))

theorem witness_trace (ha : Pᴴ=P) (hi : P*P=P)
    (ht : 3*n^2/4 ≤ RCLike.re P.trace) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 1024*b*γ^2*R ≤ n^9) (he : d*R+c*γ ≤ n^3/8) :
    n^3/2 ≤ ∑ t ∈ witnesses A B C P b c d, RCLike.re (D t).trace := by
  let J := outliers X B C b
  let W := witnesses A B C P b c d
  let f := fun t => RCLike.re (D t).trace
  have hj : W ⊆ J := filter_subset _ _
  have hl : ∑ t ∈ J \ W, f t ≤ d*R+c*γ := by
    calc
      _ ≤ ∑ t ∈ J \ W, (d+c*weights A B C t) := by
        apply sum_le_sum
        intro t ht
        exact le_of_not_gt fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩)
      _ ≤ ∑ t, (d+c*weights A B C t) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ =>
          add_nonneg hd (mul_nonneg hc (weights_nonneg _ _ _ _))
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm R]
  have hu : (∑ t ∈ univ \ J, f t) ≤ n^3/8 := nonoutlier_trace A B C P ha hi b hb hs
  have hh : ∑ t, f t = n * RCLike.re P.trace := total A B C P hid
  rw [← sum_sdiff (subset_univ J),← sum_sdiff hj] at hh
  change _ ≤ ∑ t ∈ W, f t
  linarith only [hl,hu,hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Fintype.card ι)),he]

#print axioms tests
#print axioms witness_trace
end
end GrowthSpreadNext
