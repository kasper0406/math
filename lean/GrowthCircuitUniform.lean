import GrowthCircuitEqual

/-! Uniform exact cyclic equality. The scalar c is the reciprocal bias.
The six indices are unrestricted. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]

def Uniform (a : ℝ) (F G K : A → Matrix H H ℂ) : Prop :=
  0 < a ∧ Dense (fun _ => a) F G K

variable {a : ℝ} {F G K : A → Matrix H H ℂ}

omit [Fintype H] in
theorem Uniform.game (hu : Uniform a F G K) (i j k l m o : H) :
    (a:ℂ) * ∑ s, F s i m * (G s j o * K s k l) =
      if i = l ∧ j = m ∧ k = o then 1 else 0 := by
  have he := congrArg (fun M => M (i,j,k) (l,m,o)) hu.2.2.2.2.2
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,
    Matrix.one_apply,Prod.mk.injEq,mul_sum] using he

theorem Uniform.formula (hu : Uniform a F G K) :
    (∑ s, term ((a:ℂ) • F s) (G s) (K s) = 1) ∧
    price (fun s => (a:ℂ) • F s) G K =
      (Fintype.card H:ℝ)^3 * (Fintype.card A * a) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hu.2.literal

/-- A real rank-R formula gives at most 32R equally weighted phase products. -/
theorem real_uniform (X Y Z : A → Matrix H H ℝ) (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (k : ℕ) (hk : Fintype.card H = 2^k)
    (p : ℕ) (hp : 0 < p) (h : 2 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    ∃ (m : Eight A → ℕ) (a : ℝ) (F G K : Pool m → Matrix H H ℂ),
      Uniform a F G K ∧ Fintype.card (Pool m) ≤ 32 * Fintype.card A ∧
      (Fintype.card H:ℝ)^3 * (Fintype.card (Pool m) * a) ≤
        2 * (8*(p:ℝ))^3 * price X Y Z := by
  have : Nonempty H := Fintype.card_pos_iff.mp (by rw [hk]; positivity)
  obtain ⟨_,_,_,_,hd,hw⟩ := real_dense X Y Z hid k hk p hp h
  obtain ⟨m,a,F,G,K,ha,hc,hu,hl⟩ := hd.equal
  refine ⟨m,a,F,G,K,⟨ha,hu⟩,hc.trans_eq ?_,?_⟩
  · simp only [Eight,Fintype.card_prod,Fintype.card_bool]; ring
  · apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (Fintype.card H:ℝ)^3)).trans
    rw [mul_left_comm,hw,mul_assoc]

/-- At complex rank R the rank loss is at most 128. -/
theorem complex_uniform (X Y Z : A → Matrix H H ℂ) (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (k : ℕ) (hk : Fintype.card H = 2^k)
    (p : ℕ) (hp : 0 < p) (h : 8 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    ∃ (m : Batch A → ℕ) (a : ℝ) (F G K : Pool m → Matrix H H ℂ),
      Uniform a F G K ∧ Fintype.card (Pool m) ≤ 128 * Fintype.card A ∧
      (Fintype.card H:ℝ)^3 * (Fintype.card (Pool m) * a) ≤
        8 * (8*(p:ℝ))^3 * price X Y Z := by
  have : Nonempty H := Fintype.card_pos_iff.mp (by rw [hk]; positivity)
  obtain ⟨_,_,_,_,hd,hw⟩ := complex_dense X Y Z hid k hk p hp h
  obtain ⟨m,a,F,G,K,ha,hc,hu,hl⟩ := hd.equal
  refine ⟨m,a,F,G,K,⟨ha,hu⟩,hc.trans_eq ?_,?_⟩
  · rw [batch_card]; ring
  · apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (Fintype.card H:ℝ)^3)).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by ring)

#print axioms Uniform.game
#print axioms Uniform.formula
#print axioms real_uniform
#print axioms complex_uniform
end
end GrowthCircuit
