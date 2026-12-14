import GrowthRouteBlock

/-! A rank-independent lower bound after arbitrarily recompiling batches of
copies that retain the specified coefficients. The normalization is absorbed
into the weights. A copy may be split fractionally across several batches. -/
namespace GrowthRoute
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem combine (A D Q K b m S G : ℝ)
    (ha : 0 ≤ A) (hd : 0 < D) (hk : 0 ≤ K) (hk' : 2*K ≤ D)
    (he : b^2 ≤ K*m) (hc : D^2*m ≤ D*b^2 + 2*S)
    (ht : A*S ≤ Q*(D*G^2)) : A*D*b^2 ≤ 4*Q*K*G^2 := by
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = 2*A*D^2*b^2 - A*D^2*b^2 := by ring
    _ ≤ 2*A*D^2*(K*m) - A*D*(2*K)*b^2 := by
      apply sub_le_sub (mul_le_mul_of_nonneg_left he (by positivity))
      rw [show A*D^2 = A*D*D by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity)) (sq_nonneg _)
    _ = 2*A*K*(D^2*m) - 2*A*K*(D*b^2) := by ring
    _ ≤ 2*A*K*(D*b^2 + 2*S) - 2*A*K*(D*b^2) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl
    _ = 4*K*(A*S) := by ring
    _ ≤ 4*K*(Q*(D*G^2)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

variable {𝕜 σ ι ρ τ α C H U β : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype τ] [Fintype α] [Nonempty α]
  [Fintype C] [Fintype H] [Fintype U] [Fintype β]
  {tag : C → α → Finset α} (P : Probe tag H U σ ι)

theorem one_batch (hc : Covers tag) (K : ℝ) (hk : 0 ≤ K)
    (hk' : 2*K ≤ Fintype.card α)
    (g : τ → ℝ) (Z : Matrix τ α 𝕜) (v : ρ → Out 𝕜 σ ι)
    (hz : ∀ t x, ‖Z t x‖^2 = g t)
    (he : (∑ t, g t)^2 ≤ K * ∑ t, (g t)^2)
    (ht : Detects P Z v 1) :
    ((Fintype.card H : ℝ)^2 * Fintype.card U * Fintype.card α) * (∑ t, g t)^2 ≤
      4 * (Fintype.card C : ℝ) * K * (growth v)^2 := by
  refine combine _ _ _ _ _ _ _ _ (by positivity) (by positivity) hk hk' he
    ((gram_lower g Z hz).trans (gram_cover g Z hz tag hc)) ?_
  simpa only [one_pow,mul_one,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using
    sum_le_sum (s := univ) (fun c _ => label_score P Z v 1 ht c)

/-- Arbitrary output decompositions are permitted in each batch, provided
they pass the selected Gram coefficient tests. The batch size K is an upper
bound on the effective support, so ordinary partitions also qualify. -/
theorem batches (hc : Covers tag) (K : ℝ) (hk : 0 ≤ K)
    (hk' : 2*K ≤ Fintype.card α)
    (g : β → τ → ℝ) (Z : β → Matrix τ α 𝕜) (v : β → ρ → Out 𝕜 σ ι)
    (hz : ∀ i t x, ‖Z i t x‖^2 = g i t)
    (he : ∀ i, (∑ t, g i t)^2 ≤ K * ∑ t, (g i t)^2)
    (ht : ∀ i, Detects P (Z i) (v i) 1) (hm : ∑ i, ∑ t, g i t = 1) :
    (Fintype.card H : ℝ)^2 * Fintype.card U * Fintype.card α ≤
      4 * (Fintype.card C : ℝ) * K * (∑ i, growth (v i))^2 := by
  have hh := sum_squared (a := (Fintype.card H : ℝ)^2 * Fintype.card U * Fintype.card α)
    (b := 4 * (Fintype.card C : ℝ) * K) (by positivity) (by positivity)
    (fun i => ∑ t, g i t) (fun i => growth (v i)) (fun i => growth_nn _)
    (fun i => one_batch P hc K hk hk' (g i) (Z i) (v i) (hz i) (he i) (ht i))
  rwa [hm,one_pow,mul_one] at hh

omit [Nonempty α] in
theorem effective (K : ℝ) (g : τ → ℝ)
    (h : ((univ.filter (fun t => g t ≠ 0)).card : ℝ) ≤ K) :
    (∑ t, g t)^2 ≤ K * ∑ t, (g t)^2 := by
  classical
  let S := univ.filter (fun t => g t ≠ 0)
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
  have h1 : (∑ t ∈ S, g t) = ∑ t, g t := by
    simp only [S,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split <;> simp_all
  have h2 : (∑ t ∈ S, (g t)^2) = ∑ t, (g t)^2 := by
    simp only [S,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split <;> simp_all
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,h1,h2] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))

#print axioms batches
end
end GrowthRoute
