import GrowthCircuitMoment

/-! One choice of signs controls every scalar test in a finite list. -/
namespace GrowthCircuit
open Finset GrowthBatch Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]

def ratio (x : H → ℝ) (e : Sign H) := total x e ^ 2 / ∑ i, x i ^ 2

omit [DecidableEq H] in
theorem ratio_nonneg (x : H → ℝ) (e : Sign H) : 0 ≤ ratio x e := by
  unfold ratio; positivity

theorem ratio_sum (x : H → ℝ) (p : ℕ) (hp : 0 < p) :
    ∑ e, ratio x e ^ p ≤ moment p * Fintype.card (Sign H) := by
  simp only [ratio,div_pow,← pow_mul,← sum_div]
  rcases (sum_nonneg (s := univ) (fun i _ => sq_nonneg (x i))).eq_or_lt with h|h
  · rw [← h,zero_pow hp.ne',div_zero]
    have := moment_pos p
    positivity
  exact (div_le_iff₀ (pow_pos h p)).mpr (khintchine x p)

theorem pick (x : A → H → ℝ) (p : ℕ) (hp : 0 < p) (L : ℝ) (hL : 0 ≤ L)
    (ht : Fintype.card A * moment p < L^p) :
    ∃ e, ∀ a, total (x a) e ^ 2 ≤ L * ∑ i, x a i ^ 2 := by
  have he : ∃ e, ∑ a, ratio (x a) e ^ p < L ^ p := by
    by_contra! h
    have hu := sum_le_sum (s := univ) (fun e _ => h e)
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
    have hv := hu.trans (sum_le_sum (fun a _ => ratio_sum (x a) p hp))
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm (Fintype.card (Sign H) : ℝ)] at hv
    exact (not_le_of_gt ht) (le_of_mul_le_mul_right hv (by positivity))
  obtain ⟨e,he⟩ := he
  refine ⟨e,fun a => ?_⟩
  have h : ratio (x a) e ^ p < L^p :=
    lt_of_le_of_lt (single_le_sum (f := fun b => ratio (x b) e^p)
      (fun b _ => pow_nonneg (ratio_nonneg _ _) _) (mem_univ a)) he
  have hh : ratio (x a) e ≤ L :=
    le_of_not_gt fun hlt => not_lt_of_ge (pow_le_pow_left₀ hL hlt.le p) h
  rcases (sum_nonneg (s := univ) (fun i _ => sq_nonneg (x a i))).eq_or_lt with h0|h0
  · have hz (i) : x a i = 0 := by
      have hi := single_le_sum (f := fun b => x a b ^ 2) (fun b _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp [total,hz]
  exact (div_le_iff₀ h0).mp hh

variable {D : Matrix H H ℝ} {d : ℝ}

structure Flat (D : Matrix H H ℝ) (d : ℝ) : Prop where
  orth : D * Dᵀ = 1
  bound : ∀ i j, D i j ^ 2 ≤ d

def turn (D : Matrix H H ℝ) (e : Sign H) : Matrix H H ℝ :=
  Matrix.of fun i j => D i j * sgn ℝ e j

theorem Flat.turn (hd : Flat D d) (e : Sign H) : (GrowthCircuit.turn D e) * (GrowthCircuit.turn D e)ᵀ = 1 := by
  rw [← hd.orth]
  ext i j
  simp only [GrowthCircuit.turn,Matrix.mul_apply,Matrix.of_apply,transpose_apply]
  exact sum_congr rfl fun k _ => by rw [mul_mul_mul_comm,sgn_sq,mul_one]

theorem spread (hd : Flat D d) (M : A → Matrix H H ℝ)
    (p : ℕ) (hp : 0 < p) (L : ℝ) (hL : 0 ≤ L)
    (ht : Fintype.card (A × H × H) * moment p < L^p) :
    ∃ U : Matrix H H ℝ, U * Uᵀ = 1 ∧ ∀ a i j,
      (U * M a) i j ^ 2 ≤ (L*d) * ∑ k, M a k j ^ 2 := by
  let f (z : A × H × H) (k) := D z.2.1 k * M z.1 k z.2.2
  obtain ⟨e,he⟩ := pick f p hp L hL ht
  refine ⟨turn D e,hd.turn e,?_⟩
  intro a i j
  have ht' : (turn D e * M a) i j = total (f (a,i,j)) e := by
    rw [Matrix.mul_apply,total]
    exact sum_congr rfl fun k _ => by simp only [turn,Matrix.of_apply,f]; ring
  rw [ht',mul_assoc]
  apply (he (a,i,j)).trans
  apply mul_le_mul_of_nonneg_left _ hL
  rw [mul_sum]
  exact sum_le_sum fun k _ => by
    dsimp [f]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hd.bound i k) (sq_nonneg _)

#print axioms spread
end
end GrowthCircuit
