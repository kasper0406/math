import GrowthFusionProjection

/-! A rank cap for resolving the identity by arbitrary matrices.
This extends the rank-one argument in GrowthGadget. -/
namespace GrowthFusion
open Matrix Module Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I A : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype A]

-- As in GrowthSpill.rank_add, with no tensor infrastructure required.
private theorem rank_add (B C : Matrix I I 𝕜) :
    (B+C).rank ≤ B.rank+C.rank := by
  let b := Pi.basisFun 𝕜 I
  rw [rank_eq_finrank_range_toLin _ b b,rank_eq_finrank_range_toLin B b b,
    rank_eq_finrank_range_toLin C b b,map_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype A] in
private theorem rank_sum (B : A → Matrix I I 𝕜) (s : Finset A) :
    (∑ t ∈ s, B t).rank ≤ ∑ t ∈ s, (B t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

theorem clip (B : A → Matrix I I 𝕜) (w r : A → ℝ)
    (hid : ∑ a, B a = 1) (hr : ∀ a, ((B a).rank : ℝ) ≤ r a)
    (hw : ∀ a (Q : Matrix I I 𝕜), Qᴴ=Q → Q*Q=Q → RCLike.re (Q * B a).trace ≤ w a) :
    (Fintype.card I : ℝ) ≤ ∑ a, min (r a) (w a) := by
  classical
  let s := univ.filter (fun a => r a ≤ w a)
  obtain ⟨P,ha,hi,hp,hn⟩ := projector (∑ a ∈ s, B a)
  let Q := 1 - P
  have hqa : Qᴴ = Q := by simp [Q,ha]
  have hqi : Q*Q = Q := by
    rw [show Q = 1 - P from rfl, Matrix.sub_mul, Matrix.mul_sub P, Matrix.one_mul,
      Matrix.mul_one, hi, sub_self, sub_zero]
  have hs : RCLike.re P.trace ≤ ∑ a ∈ s, min (r a) (w a) := by
    rw [← GrowthSpan.projection_norm_sq P ha hi,hn]
    apply (Nat.cast_le.mpr (rank_sum B s)).trans
    rw [Nat.cast_sum]
    exact sum_le_sum fun a h => le_min (hr a) ((hr a).trans (mem_filter.mp h).2)
  have he : Q * (∑ a ∈ sᶜ, B a) = Q := by
    have hz : Q * (∑ a ∈ s, B a) = 0 := by
      rw [show Q = 1-P from rfl,Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
    have ht := sum_add_sum_compl s B
    rw [hid] at ht
    rw [← zero_add (Q * _),← hz,← Matrix.mul_add,ht,Matrix.mul_one]
  have hc : RCLike.re Q.trace ≤ ∑ a ∈ sᶜ, min (r a) (w a) := by
    rw [← he,Matrix.mul_sum,trace_sum,map_sum]
    refine sum_le_sum fun a h => ?_
    have hl : w a < r a := lt_of_not_ge (fun hu =>
      mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,hu⟩))
    exact le_min ((hw a Q hqa hqi).trans hl.le) (hw a Q hqa hqi)
  rw [← sum_add_sum_compl s]
  apply le_trans _ (add_le_add hs hc)
  simp [Q]

theorem weighted {ω : Type*} [Fintype ω] (q c t r : ω → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i ≤ r i) (htc : ∀ i, t i ≤ c i * q i) :
    (∑ i, t i)^3 ≤ (∑ i, c i)^2 * ∑ i, r i * q i ^ 2 := by
  have hr (i : ω) := (ht i).trans (ht1 i)
  have h₁ : (∑ i, t i)^2 ≤ (∑ i, c i) * ∑ i, t i * q i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hc i)
      (fun i _ => mul_nonneg (ht i) (hq i)) ?_
    intro i _
    rw [sq, ← mul_left_comm (t i)]
    exact mul_le_mul_of_nonneg_left (htc i) (ht i)
  have h₂ : (∑ i, t i * q i)^2 ≤ (∑ i, t i) * ∑ i, r i * q i ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ht i)
      (fun i _ => mul_nonneg (hr i) (sq_nonneg _)) ?_
    intro i _
    rw [mul_pow,← mul_assoc,sq (t i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht1 i) (ht i)) (sq_nonneg _)
  have h0 := sum_nonneg (s := univ) (fun i _ => ht i)
  rcases h0.eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (hr i) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((∑ i, t i)^2)^2 := by ring
    _ ≤ ((∑ i, c i) * ∑ i, t i * q i)^2 := by gcongr
    _ = _ := mul_pow _ _ 2
    _ ≤ (∑ i, c i)^2 * ((∑ i, t i) * ∑ i, r i * q i ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := mul_left_comm _ _ _

#print axioms clip
#print axioms weighted
end
end GrowthFusion
