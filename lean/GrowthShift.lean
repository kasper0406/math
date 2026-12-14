import GrowthExceptions

namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def shift (i j : ι) (D A : M) := A - A i j • D

variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

theorem shift_exact (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (i j : ι) (D : M) :
    (∑ t, term (shift i j D (A t)) (B t) (C t)) +
      (∑ k : ι, term D (single j k 1) (single k i 1)) = 1 := by
  ext ⟨x,y,z⟩ ⟨u,v,w⟩
  have he (l m : ι) := congrArg (fun Z => Z (l,y,z) (u,m,w)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he
  have hr : ∑ k : ι, term D (single j k 1) (single k i 1) (x,y,z) (u,v,w) =
      D x v * (if i=u ∧ y=j ∧ z=w then 1 else 0) := by
    rw [sum_eq_single w]
    · by_cases h₁ : i=u <;> by_cases h₂ : j=y <;> by_cases h₃ : w=z <;>
        simp [term_apply,h₁,h₂,h₃,eq_comm (a:=y) (b:=j),
          eq_comm (a:=z) (b:=w)]
    · intro k _ h
      simp [term_apply,Matrix.single_apply,h]
    · simp
  rw [Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply,hr,← he i j,mul_sum,← sum_add_distrib]
  refine Eq.trans ?_ ((he x v).trans (by simp [Matrix.one_apply]))
  refine sum_congr rfl fun t _ => ?_
  simp only [shift,term_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem shift_price (h : Efficient b ε A B C) (i j : ι) (D : M) :
    ∑ t, (weights A B C t - growth (shift i j D (A t)) (B t) (C t)) ≤
      n*‖D‖ + n*b + ε := by
  let X : τ ⊕ ι → M := Sum.elim (fun t => shift i j D (A t)) (fun _ => D)
  let Y : τ ⊕ ι → M := Sum.elim B (fun k => single j k 1)
  let Z : τ ⊕ ι → M := Sum.elim C (fun k => single k i 1)
  have hid : ∑ t, term (X t) (Y t) (Z t) = 1 := by
    rw [Fintype.sum_sum_type]
    exact shift_exact A B C h.1 i j D
  have hp := h.2 _ ⟨_,inferInstance,X,Y,Z,hid,rfl⟩
  have hu (x y : ι) : ‖(single x y 1 : M)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [GrowthAlignment.rowSquare,sum_eq_single x]
    · rw [sum_eq_single y]
      · simp
      · intro z _ hzy
        simp [Ne.symm hzy]
      · simp
    · intro z _ hzx
      simp [Ne.symm hzx]
    · simp
  simp only [price,weights,growth,X,Y,Z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.card_sum,Nat.cast_add,hu,mul_one,sum_const,card_univ,nsmul_eq_mul] at hp
  rw [sum_sub_distrib]
  unfold weights growth
  linarith only [hp]

theorem shift_square (A D : M) (i j : ι) :
    ‖shift i j D A‖^2 = ‖A‖^2 -
      2 * RCLike.re ((A i j • D)*Aᴴ).trace + ‖A i j‖^2*‖D‖^2 := by
  let Z := A i j • D
  have he := congrArg RCLike.re (square_trace (A - Z))
  have hc : A*Zᴴ = (Z*Aᴴ)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [RCLike.ofReal_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,hc,trace_conjTranspose,square_trace,square_trace] at he
  simp only [map_sub,RCLike.ofReal_re,RCLike.star_def,RCLike.conj_re] at he
  have hz : ‖Z‖^2 = ‖A i j‖^2 * ‖D‖^2 := by rw [show Z = _ from rfl,norm_smul,mul_pow]
  rw [hz] at he
  change ‖A-Z‖^2 = ‖A‖^2 - 2*RCLike.re (Z*Aᴴ).trace + _
  linarith only [he]

theorem shift_save (A B C D : M) (i j : ι) :
    growth A B C * (2 * RCLike.re (((unitFactor A i j) • D)*(unitFactor A)ᴴ).trace -
      ‖unitFactor A i j‖^2 * ‖D‖^2) ≤
      2 * (growth A B C - growth (shift i j D A) B C) := by
  by_cases hx : A = 0
  · simp [hx,shift,growth]
  have h := shift_square (unitFactor A) D i j
  rw [unit_norm A hx] at h
  have hh : shift i j D (unitFactor A) = ((‖A‖ : 𝕜)⁻¹) • shift i j D A := by
    simp [shift,unitFactor,smul_sub,smul_smul]
  have hn : ‖A‖*‖shift i j D (unitFactor A)‖ = ‖shift i j D A‖ := by
    rw [hh,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg A),
      ← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_mul]
  have hk : 2*RCLike.re (((unitFactor A i j) • D)*(unitFactor A)ᴴ).trace -
      ‖unitFactor A i j‖^2 * ‖D‖^2 ≤ 2*(1-‖shift i j D (unitFactor A)‖) := by
    nlinarith only [h,sq_nonneg (1-‖shift i j D (unitFactor A)‖)]
  have hg : 0 ≤ growth A B C := by unfold growth; positivity
  refine (mul_le_mul_of_nonneg_left hk hg).trans_eq ?_
  unfold growth
  rw [← hn]
  ring

end
end GrowthRepair
