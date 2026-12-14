import GrowthCircuitRotate

/-! Walsh matrices on every power-of-two index set and a simple
choice of moment for logarithmic loss. -/
namespace GrowthCircuit
open Finset Matrix
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]

def walsh₂ : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => (if i ∧ j then -1 else 1) / Real.sqrt 2

theorem two : Flat walsh₂ 2⁻¹ := by
  have hh : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hz : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · ext i j
    rw [Matrix.mul_apply,Fintype.sum_bool]
    cases i <;> cases j <;> norm_num [walsh₂,Matrix.one_apply] <;> field_simp <;> nlinarith
  · intro i j
    cases i <;> cases j <;> norm_num [walsh₂,div_pow,hh]

theorem Flat.extend {D : Matrix H H ℝ} {d : ℝ} (hd : Flat D d) :
    Flat (walsh₂ ⊗ₖ D) (2⁻¹ * d) := by
  constructor
  · rw [← kroneckerMap_transpose,← mul_kronecker_mul,hd.orth,two.orth,one_kronecker_one]
  · rintro ⟨i,p⟩ ⟨j,q⟩
    rw [kroneckerMap_apply,mul_pow]
    exact mul_le_mul (two.bound i j) (hd.bound p q) (sq_nonneg _) (by norm_num)

theorem Flat.rename {D : Matrix H H ℝ} {d : ℝ} (hd : Flat D d) (e : J ≃ H) :
    Flat (D.submatrix e e) d := by
  constructor
  · rw [transpose_submatrix,submatrix_mul_equiv,hd.orth]
    ext i j
    simp [Matrix.one_apply]
  · exact fun i j => hd.bound _ _

theorem walsh (k : ℕ) (hk : Fintype.card H = 2^k) :
    ∃ D : Matrix H H ℝ, Flat D (Fintype.card H : ℝ)⁻¹ := by
  induction k generalizing H with
  | zero =>
    have u : Flat (1 : Matrix Unit Unit ℝ) 1 := by
      exact ⟨by simp,fun i j => by simp⟩
    let e := Fintype.equivOfCardEq (α:=H) (β:=Unit) (by simp [hk])
    rw [hk]
    simpa using (show ∃ D : Matrix H H ℝ, Flat D 1 from ⟨_,u.rename e⟩)
  | succ k ih =>
    obtain ⟨D,hd⟩ := ih (H:=Fin (2^k)) (by simp)
    let e := Fintype.equivOfCardEq (α:=H) (β:=Bool × Fin (2^k))
      (by simp [hk,pow_succ,mul_comm])
    refine ⟨(walsh₂ ⊗ₖ D).submatrix e e,?_⟩
    simpa [hk,pow_succ,mul_comm] using hd.extend.rename e

theorem moment_le (p : ℕ) : moment p ≤ (4*(p:ℝ))^p := by
  induction p with
  | zero => simp [moment]
  | succ p ih =>
    rw [moment,pow_succ']
    apply mul_le_mul _ _ (moment_pos _).le (by positivity)
    · push_cast; linarith
    · exact ih.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p)

theorem threshold (A H : Type) [Fintype A] [Fintype H]
    (p : ℕ) (h : 2 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    Fintype.card ((A ⊕ A) × H × H) * moment p < (8 * (p:ℝ))^p := by
  have hh : (Fintype.card ((A ⊕ A) × H × H) : ℝ) < (2:ℝ)^p := by
    have hc : Fintype.card ((A ⊕ A) × H × H) = 2 * Fintype.card A * (Fintype.card H)^2 := by
      simp only [Fintype.card_prod,Fintype.card_sum]; ring
    exact_mod_cast hc.trans_lt h
  apply (mul_lt_mul_of_pos_right hh (moment_pos p)).trans_le
  rw [show 8*(p:ℝ) = 2*(4*(p:ℝ)) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_left (moment_le _) (by positivity)

#print axioms walsh
#print axioms threshold
end
end GrowthCircuit
