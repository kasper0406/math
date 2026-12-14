import GrowthInternalWeight

/-! A normalized form for a collection of locally recompiled batches.
The selected phase-kernel ranks alone enter the bounds. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open GrowthRoute.Mixed (Label Phase main kernel)
open GrowthRoute.Digits (radix)
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem normalized (D V M T Q K G L R E e W : ℝ)
    (hd : 0 < D) (hv : 0 < V) (hm : 0 ≤ M) (hq : 0 ≤ Q) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hg : 0 ≤ G) (he : 0 ≤ E) (ht : M ≤ T * D) (hG : G ≤ L * (V * M^2))
    (hE : E ≤ e^2 * (V * M^2))
    (h : D^5 * V^2 * W^2 ≤ Q * (Real.sqrt K * G + Real.sqrt (D*V*M*R*E))^2) :
    M * W^2 ≤ 2 * Q * T^4 * (T * K * L^2 + R * e^2) := by
  have ha (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith [sq_nonneg (a-b)]
  have he' := h.trans (mul_le_mul_of_nonneg_left (ha _ _) hq)
  rw [mul_pow,Real.sq_sqrt hk,Real.sq_sqrt (by positivity)] at he'
  have hu := he'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hG 2) hk)
        (mul_le_mul_of_nonneg_left hE (show 0 ≤ D*V*M*R by positivity)))
      (show 0 ≤ (2:ℝ) by norm_num)) hq)
  apply le_of_mul_le_mul_right _ (show 0 < D^5 * V^2 by positivity)
  calc
    _ = M * (D^5 * V^2 * W^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu hm
    _ = 2 * Q * V^2 * (K * L^2 * M^5 + D * R * e^2 * M^4) := by ring
    _ ≤ 2 * Q * V^2 * (K * L^2 * (T*D)^5 + D * R * e^2 * (T*D)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm ht 5) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm ht 4) (by positivity))) (by positivity)
    _ = _ := by ring

variable {q d b : ℕ} [NeZero d] [NeZero b]
  {τ β ρ I J K : Type} [Fintype τ] [Fintype ρ] [Fintype I] [Fintype J] [Fintype K]

omit [NeZero b] in
theorem rank_price (z : β → τ → Phase q) (g : β → τ → ℂ) (w : β → ρ → Output q b I J K)
    (S : Finset β) (N : ℝ) (hr : ∀ i ∈ S, rankAt d z g i ≤ N) :
    (∑ i ∈ S, Real.sqrt (rankAt d z g i) * growth (w i)) ≤
      Real.sqrt N * ∑ i ∈ S, growth (w i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hr i hi))
    (sum_nonneg fun _ _ => by unfold mass; positivity)

/-- Sharp estimate on the total absolute weight furnished by the selected
batches, if their internal cyclic coefficients are exact. -/
theorem exact_weight (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b I J K) (S : Finset β)
    (hv : ∀ i ∈ S, ∀ h p a, cyclic (w i) h p a = target (z i) (s i) (g i) h p)
    (N : ℝ) (hn : 0 ≤ N) (hr : ∀ i ∈ S, rankAt d z g i ≤ N) :
    (d:ℝ)^(5*q) * (volume I J K)^2 * (weight g S)^2 ≤
      ((q:ℝ)+1)*N*(∑ i ∈ S, growth (w i))^2 := by
  have he : errSq z s g w S = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun h _ => ?_
    have hh : residual (z i) (s i) (g i) (w i) h = 0 := by
      ext j p
      simp [residual,hv i hi]
    simp [hh]
  have hw := weighted hb z hz s g w S
  rw [he,mul_zero,Real.sqrt_zero,add_zero] at hw
  have hf := pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _)
      (sum_nonneg fun _ _ => by unfold mass; positivity)) (rank_price z g w S N hr) 2
  rw [mul_pow, Real.sq_sqrt hn] at hf
  rw [mul_assoc ((q:ℝ)+1)]
  exact hw.trans (mul_le_mul_of_nonneg_left hf (by positivity))

/-- If the sum of growth is L times the elementary cost V M² or less
and the total squared error is at most e² V M², then low-rank batches
can supply only the indicated weight. T may be chosen as M / d^q. -/
theorem concentration (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b I J K) (S : Finset β)
    (M T N L e : ℝ) (hv : 0 < volume I J K) (hm : M = (4*(b:ℝ))^(q+5))
    (ht : M ≤ T*(d:ℝ)^q) (hn : 0 ≤ N) (hr : ∀ i ∈ S, rankAt d z g i ≤ N)
    (hg : (∑ i ∈ S, growth (w i)) ≤ L*(volume I J K*M^2))
    (he : errSq z s g w S ≤ e^2*(volume I J K*M^2)) :
    M * (weight g S)^2 ≤
      2 * ((q:ℝ)+1) * T^4 * (T*N*L^2 + (∑ i ∈ S, rankAt d z g i)*e^2) := by
  have h := weighted hb z hz s g w S
  have hg' (i) : 0 ≤ growth (w i) := sum_nonneg fun _ _ => by unfold mass; positivity
  have hf := pow_le_pow_left₀ (add_nonneg
      (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (hg' i)) (Real.sqrt_nonneg _))
    (add_le_add_left (rank_price z g w S N hr)
      (Real.sqrt ((d:ℝ)^q * volume I J K * (4*(b:ℝ))^(q+5) *
          (∑ i ∈ S, rankAt d z g i) * errSq z s g w S))) 2
  have hu := h.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [← hm, mul_comm 5 q, pow_mul] at hu
  exact normalized _ _ _ _ _ _ _ _ _ _ _ _
    (pow_pos (by exact_mod_cast NeZero.pos d) q) hv (by rw [hm]; positivity)
    (by positivity) hn (sum_nonneg fun _ _ => by unfold rankAt; positivity)
    (sum_nonneg fun i _ => hg' i)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ht hg he hu

#print axioms exact_weight
#print axioms concentration
end
end GrowthInternal
