import GrowthSpillTotal

/-! Any low-rank surrogates on one leg must have a large weighted
operator-norm error, even if ranks vary freely between labels. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (D : τ → Matrix ι ι 𝕜) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (he : ∀ t, Small (d t) (C t - D t))

include hid hd he in
theorem basic (ha : ∀ t, ‖A t‖ ≤ 1) (hb : ∀ t, ‖B t‖ ≤ 1) {k : ℝ} (hk : 0 < k) :
    n^3 ≤ (∑ t, d t) + 2*n*((∑ t, d t)/k) + (1+k)*(∑ t, ((D t).rank:ℝ)) := by
  obtain ⟨P,hp,ht,hu⟩ := clip A d hd ha hk
  obtain ⟨Q,hq,hs,hv⟩ := clip B d hd hb hk
  let F := total A B D P Q
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := image_proj F
  have hh : ProjW H := ⟨h₁,h₂⟩
  have hr : ‖H‖^2 ≤ ∑ t, ((D t).rank:ℝ) := h₄.le.trans (rank_total A B D P Q)
  have heq : H*(liftL P * liftR Q) = F + H*total A B (C-D) P Q := by
    rw [← entire A B C hid,split A B C D,Matrix.mul_add]
    exact congrArg (· + H*total A B (C-D) P Q) h₃
  have hi := trace_test _ _ _ (projL P hp) (projR Q hq) hh
  rw [heq,trace_add,map_add] at hi
  have ht' := test A B (C-D) d hd he P Q hu hv H h₂
  have ha' := mass A B (C-D) d hd he ha hb P Q hp hq
  have hb' := kept A B C hid P Q hp hq
  rw [split A B C D,trace_add,map_add] at hb'
  unfold F at hi
  have hn : 0 ≤ n := Nat.cast_nonneg _
  linarith only [hi,ht',ha',hb',mul_le_mul_of_nonneg_left ht hn,
    mul_le_mul_of_nonneg_left hs hn,mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+k by linarith)]

theorem tradeoff {x m e : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (he : 0 ≤ e)
    (h : ∀ k : ℝ, 0 < k → x^3 ≤ e + 2*x*(e/k)+(1+k)*m) :
    (max 0 (x^3 - m - e))^2 ≤ 8*x*e*m := by
  rcases le_total (x^3-m-e) 0 with hs | hs
  · rw [max_eq_left hs,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right hs]
  by_cases hm' : m = 0
  · by_cases hp : x^3-m-e = 0
    · rw [hp,hm',mul_zero,zero_pow (by decide : 2 ≠ 0)]
    subst m
    let k := (2*x*e+1)/(x^3-0-e)
    have hk : 0 < k := div_pos (by positivity) (lt_of_le_of_ne hs (Ne.symm hp))
    have hu := h k hk
    rw [mul_zero,add_zero,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hk] at hu
    have hh : (x^3-e)*k = 2*x*e+1 := by
      unfold k
      rw [sub_zero,mul_div_cancel₀ _ (by simpa only [sub_zero] using hp)]
    linarith
  by_cases hp : x^3-m-e = 0
  · rw [hp,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let k := (x^3-m-e)/(2*m)
  have hk : 0 < k := div_pos (lt_of_le_of_ne hs (Ne.symm hp)) (by positivity)
  have hu := h k hk
  have hh : k*(2*m) = x^3-m-e := div_mul_cancel₀ _ (by positivity)
  have hq : (x^3-m-e)/2 ≤ 2*x*(e/k) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hk] at hq
  linarith only [mul_le_mul_of_nonneg_right hq hm,congrArg (fun z => z*(x^3-m-e)) hh]

#print axioms basic
#print axioms tradeoff

end
end GrowthSpill
