import SmithTensorPower
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A one-leg certificate from an orbit of linear forms. It uses ordinary
slot permutations and an evaluation matrix. No group algebra splitting or
division by group orders is needed. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K H D : Type} [Field K] [Fintype H] [Fintype D]
    {q : Law D} {F : D → K} {σ : H → Equiv.Perm D} {r : ℝ}

/-- The rows B are tests on heavy words. Linear combinations of translated
rows isolate m independent copies of F with total weight at least r. -/
def Witness (q : Law D) (F : D → K) (σ : H → Equiv.Perm D) (r : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (b : ℝ)
    (B : Matrix J D K) (T : Matrix J H K),
    0 ≤ b ∧ r ≤ (Fintype.card J : ℝ) * b ∧
    (∀ i x, B i x ≠ 0 → b ≤ q.w x) ∧
    ∀ i j x, ∑ a, T j a * B i (σ a x) = if i = j then F x else 0

variable [DecidableEq D] {N : Matrix D D K}

theorem orbit_test {J : Type} [Fintype J] [DecidableEq J]
    (B : Matrix J D K) (T : Matrix J H K)
    (ht : ∀ i j x, ∑ a, T j a * B i (σ a x) = if i = j then F x else 0)
    (hn : N.det ≠ 0) (x : D) (i j : J) :
    ∑ y, (B * N⁻¹) i y * (∑ a, T j a * (N.submatrix id (σ a) * N⁻¹) y x) =
      if i = j then ∑ k, F k * N⁻¹ k x else 0 := by
  have he (a : H) :
      B * N⁻¹ * (N.submatrix id (σ a) * N⁻¹) = B.submatrix id (σ a) * N⁻¹ := by
    have hh : B * N⁻¹ * N.submatrix id (σ a) = B.submatrix id (σ a) := by
      change (B * N⁻¹).submatrix id id * N.submatrix id (σ a) = _
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
          Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.mul_one]
    rw [← Matrix.mul_assoc,hh]
  simp only [Finset.mul_sum,mul_left_comm ((B * N⁻¹) i _)]
  rw [sum_comm]
  simp only [← Finset.mul_sum,← Matrix.mul_apply,he]
  simp only [Matrix.mul_apply,submatrix_apply,id_eq,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,ht]
  split <;> simp_all

theorem Witness.lower (h : Witness q F σ r) (ha : Adapted q N)
    (z : D → ℝ)
    (hu : ∀ a, (N.submatrix id (σ a) * N⁻¹).BlockTriangular (fun i => -z i))
    (x : D) (hx : 0 ≤ z x) (hf : ∑ k, F k * N⁻¹ k x ≠ 0) :
    r ≤ q.mean (Real.exp ∘ z) := by
  classical
  obtain ⟨J,fJ,dJ,b,B,T,hb,hr,hw,ht⟩ := h
  let S := fun y => b ≤ q.w y ∧ 0 ≤ z y
  let V : Matrix J (Subtype S) K := Matrix.of fun i y => (B * N⁻¹) i y.val
  let W : Matrix (Subtype S) J K := Matrix.of fun y j =>
    ∑ a, T j a * (N.submatrix id (σ a) * N⁻¹) y.val x
  have hn : Adapted q N⁻¹ := by
    have hid : Adapted q (1 : Matrix D D K) := by
      refine ⟨by simp,fun i j h => ?_⟩
      by_cases he : i = j
      · exact le_of_eq (congrArg q.w he)
      · exact (h (Matrix.one_apply_ne he)).elim
    simpa using adapted_mul_inv hid ha
  have he : V * W = diagonal (fun _ => ∑ k, F k * N⁻¹ k x) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply,← orbit_test B T ht ha.1 x]
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro y hy
      by_contra hne
      obtain ⟨hv,hu'⟩ := mul_ne_zero_iff.mp hne
      rw [Matrix.mul_apply] at hv
      obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hv
      have hh := (hw i k (mul_ne_zero_iff.mp hk).1).trans (hn.2 _ _ (mul_ne_zero_iff.mp hk).2)
      obtain ⟨a,_,hh'⟩ := exists_ne_zero_of_sum_ne_zero hu'
      have hz : z x ≤ z y := le_of_not_gt fun hlt =>
        (mul_ne_zero_iff.mp hh').2 (hu a (neg_lt_neg hlt))
      exact hy ⟨⟨y,hh,hx.trans hz⟩,rfl⟩
    · intro y; rfl
  have hc : Fintype.card J ≤ Fintype.card (Subtype S) := by
    have hdet : (V*W).det ≠ 0 := by rw [he,det_diagonal]; exact prod_ne_zero_iff.mpr fun _ _ => hf
    rw [← rank_of_isUnit (V*W) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))]
    exact (rank_mul_le_left V W).trans (rank_le_card_width V)
  refine hr.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb).trans ?_)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine (sum_le_sum (g := fun y : Subtype S => q.w y.val * Real.exp (z y.val))
    (fun y _ => y.property.1.trans (le_mul_of_one_le_right (q.nn _)
      (Real.one_le_exp_iff.mpr y.property.2)))).trans ?_
  have hh := Fintype.sum_subtype_add_sum_subtype S (fun y => q.w y * Real.exp (z y))
  exact (le_add_of_nonneg_right (sum_nonneg fun y _ =>
    mul_nonneg (q.nn y.val) (Real.exp_pos (z y.val)).le)).trans_eq hh

#print axioms Witness.lower
end
end SmithMixed.Flag.Joint
