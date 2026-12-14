import GrowthBatchAverage

/-! Any outer decomposition may be balanced at no growth or rank cost. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α I J K 𝕜 : Type} [RCLike 𝕜] [Fintype α]
  [Fintype I] [Fintype J] [Fintype K]

def EqualNorm (u : Atom 𝕜 I J K) (s : ℝ) : Prop :=
  ‖u.x‖ = s ∧ ‖u.y‖ = s ∧ ‖u.z‖ = s

theorem balance (u : Atom 𝕜 I J K) :
    ∃ (v : Atom 𝕜 I J K) (s : ℝ), tensor v = tensor u ∧
      EqualNorm v s ∧ 0 ≤ s ∧ s^3 = mass u := by
  by_cases hm : mass u = 0
  · refine ⟨⟨0,0,0⟩,0,?_,by simp [EqualNorm],le_rfl,by rw [hm]; norm_num⟩
    simp only [mass,mul_eq_zero,norm_eq_zero] at hm
    ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨i,j,k⟩ : 1
    rcases hm with he|he|he <;> simp [tensor,he]
  have hp : 0 ≤ mass u := by unfold mass; positivity
  let s := (mass u) ^ ((1:ℝ)/3)
  have hs : 0 ≤ s := Real.rpow_nonneg hp _
  have ht : s^3 = mass u := by
    unfold s
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  have hn := hm
  simp only [mass,mul_ne_zero_iff] at hn
  let a := s / ‖u.x‖
  let b := s / ‖u.y‖
  let c := s / ‖u.z‖
  have hab : a*(b*c) = 1 := by
    unfold a b c
    rw [div_mul_div_comm,div_mul_div_comm, show s*(s*s)=s^3 by ring, ht]
    exact div_self hm
  have hsc : (a:𝕜) * ((b:𝕜) * (c:𝕜)) = 1 := by
    rw [← RCLike.ofReal_mul,← RCLike.ofReal_mul,hab,RCLike.ofReal_one]
  refine ⟨⟨(a:𝕜) • u.x,(b:𝕜) • u.y,(c:𝕜) • u.z⟩,s,?_,?_,hs,ht⟩
  · ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨i,j,k⟩ : 1
    simp only [tensor,kronecker_apply,Matrix.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm (b:𝕜) _ (c:𝕜),mul_mul_mul_comm (a:𝕜) _ ((b:𝕜)*(c:𝕜)),hsc,one_mul]
  · simp only [EqualNorm,norm_smul,RCLike.norm_ofReal,a,b,c,
      abs_of_nonneg (div_nonneg hs (norm_nonneg _))]
    exact ⟨div_mul_cancel₀ _ hn.1,div_mul_cancel₀ _ hn.2.1,div_mul_cancel₀ _ hn.2.2⟩

theorem balanced (u : α → Atom 𝕜 I J K) :
    ∃ (v : α → Atom 𝕜 I J K) (s : α → ℝ), value v = value u ∧
      (∀ a, EqualNorm (v a) (s a)) ∧ (∀ a, 0 ≤ s a) ∧ (∑ a, (s a)^3) = growth u := by
  choose v s h using fun a => balance (u a)
  exact ⟨v,s,sum_congr rfl fun a _ => (h a).1,fun a => (h a).2.1,fun a => (h a).2.2.1,
    sum_congr rfl fun a _ => (h a).2.2.2⟩

#print axioms balanced
end
end GrowthBatch
