import GrowthSpreadNextCommon

/-! Quantitative slice restrictions for arbitrary exact formulas. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
abbrev Idx (ι : Type) := (ι × ι) × (ι × ι) × (ι × ι)
def column (A B C : M) : Matrix (Idx ι) Unit 𝕜 :=
  Matrix.of fun z _ => A z.1.1 z.1.2 * (B z.2.1.1 z.2.1.2 * C z.2.2.1 z.2.2.2)

def Proj (P : U) : Prop := Pᴴ=P ∧ P*P=P

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)

def score : ℝ :=
  ∑ t, RCLike.re (term (applyP P (A t)) (applyP Q (B t)) (applyP R (C t))).trace

theorem col_act (X Y Z : M) : (P ⊗ₖ (Q ⊗ₖ R)) * column X Y Z =
    column (applyP P X) (applyP Q Y) (applyP R Z) := by
  ext ⟨i,j,k⟩ u
  simp only [Matrix.mul_apply,Idx,Fintype.sum_prod_type,column,of_apply,applyP,
    kronecker_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  repeat' refine sum_congr rfl fun _ _ => ?_
  ring

variable [DecidableEq ι] (hid : ∑ t, term (A t) (B t) (C t) = 1)

theorem compl (hp : Proj P) : Proj (1-P) := by
  obtain ⟨ha,hi⟩ := hp
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,ha]
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hi,sub_self,sub_zero]

theorem identity : Proj (1:U) := ⟨conjTranspose_one,Matrix.one_mul _⟩

theorem project_one (X : M) : applyP 1 X = X := by
  ext i j
  simp [applyP,Matrix.one_apply]

include hid in
theorem col_trace (X Y Z : M) :
    ((∑ t, column (A t) (B t) (C t))ᴴ * column X Y Z).trace =
      (term X Y Z).trace := by
  have hh (i j k l m p : ι) :
      ∑ t, A t i m * (B t j p * C t k l) =
        if (i,j,k) = (l,m,p) then (1:𝕜) else 0 := by
    simpa only [Matrix.sum_apply,term_apply,Matrix.one_apply] using
      congrArg (fun D => D (i,j,k) (l,m,p)) hid
  simp only [Matrix.trace,diag_apply,Fintype.sum_unique,Matrix.mul_apply,Idx,
    Fintype.sum_prod_type,conjTranspose_apply,Matrix.sum_apply,column,of_apply,hh,
    apply_ite star,star_one,star_zero,ite_mul,one_mul,zero_mul,term_apply]
  simp [ite_and]


include hid in
theorem score_nonneg (hp : Proj P) (hq : Proj Q) (hr : Proj R) :
    0 ≤ score A B C P Q R := by
  let T := ∑ t, column (A t) (B t) (C t)
  let H := P ⊗ₖ (Q ⊗ₖ R)
  have he : Hᴴ * H = H := by
    unfold H
    rw [conjTranspose_kronecker,conjTranspose_kronecker,hp.1,hq.1,hr.1,
      ← mul_kronecker_mul,← mul_kronecker_mul,hp.2,hq.2,hr.2]
  have h := sq_nonneg ‖H*T‖
  have hh := congrArg RCLike.re (GrowthFrame.rect_trace (H*T))
  rw [RCLike.ofReal_re,trace_mul_comm,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Hᴴ,he] at hh
  rw [← hh] at h
  have ht : H*T = ∑ t, column (applyP P (A t)) (applyP Q (B t)) (applyP R (C t)) := by
    simp only [H,T,Matrix.mul_sum,col_act]
  rw [ht,Matrix.mul_sum,Matrix.trace_sum,map_sum] at h
  simpa only [T,col_trace A B C hid,score] using h

theorem score_first :
    score A B C (1-P) Q R = score A B C 1 Q R - score A B C P Q R := by
  have hh (X : M) : applyP (1-P) X = applyP 1 X - applyP P X := by
    ext i j
    simp only [applyP,of_apply,Matrix.sub_apply,sub_mul,sum_sub_distrib]
  simp only [score,hh,term_trace,Matrix.sub_mul,trace_sub,map_sub,sum_sub_distrib]

omit [DecidableEq ι] in
theorem score_rot :
    score A B C P Q R = score B C A Q R P := by
  refine sum_congr rfl fun t _ => ?_
  rw [term_trace,term_trace,trace_mul_comm,Matrix.mul_assoc]

omit [Fintype ι] in
include hid in
theorem rotate :
    ∑ t, term (B t) (C t) (A t) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,p⟩
  have he := congrArg (fun D => D (k,i,j) (p,l,m)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he ⊢
  simpa only [and_comm,and_left_comm,and_assoc,mul_assoc,mul_left_comm,mul_comm] using he

include hid in
theorem score_single :
    score A B C P 1 1 = n * RCLike.re P.trace := by
  rw [← total A B C P hid]
  simp only [score,project_one,term_trace,GrowthTurn.cycle,projected]
  refine sum_congr rfl fun t _ => ?_
  rw [trace_mul_comm]


theorem score_second :
    score A B C P (1-Q) R = score A B C P 1 R - score A B C P Q R := by
  rw [score_rot,score_first,score_rot A B C P 1 R,score_rot A B C P Q R]

theorem score_third :
    score A B C P Q (1-R) = score A B C P Q 1 - score A B C P Q R := by
  rw [score_rot,score_second,score_rot A B C P Q 1,score_rot A B C P Q R]

include hid in
/-- Joint projection loses at most n for every discarded coefficient
dimension. No assumptions on the formula's count or growth. -/
theorem retain (hp : Proj P) (hq : Proj Q) (hr : Proj R) :
    n * (RCLike.re P.trace + RCLike.re Q.trace + RCLike.re R.trace - 2*n^2)
      ≤ score A B C P Q R := by
  have hd := rotate A B C hid
  have he := rotate B C A hd
  have h₁ := score_nonneg A B C (1-P) (1-Q) 1 hid (compl P hp) (compl Q hq) identity
  have h₂ := score_nonneg A B C (1-P) 1 (1-R) hid (compl P hp) identity (compl R hr)
  have h₃ := score_nonneg A B C P (1-Q) (1-R) hid hp (compl Q hq) (compl R hr)
  simp only [score_first,score_second,score_third] at h₁ h₂ h₃
  have h₀ := score_single A B C 1 hid
  rw [trace_one,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul] at h₀
  have hA := score_single A B C P hid
  have hB := (score_rot A B C 1 Q 1).trans (score_single B C A Q hd)
  have hC := (score_rot A B C 1 1 R).trans
    ((score_rot B C A 1 R 1).trans (score_single C A B R he))
  linarith only [h₀,h₁,h₂,h₃,hA,hB,hC]

include hid in
theorem residual (hp : Proj P) (hq : Proj Q) (hr : Proj R) :
    n * (RCLike.re P.trace + RCLike.re Q.trace + RCLike.re R.trace - 2*n^2)
      ≤ ∑ t, growth (applyP P (A t)) (applyP Q (B t)) (applyP R (C t)) :=
  (retain A B C P Q R hid hp hq hr).trans (sum_le_sum fun _ _ => GrowthCut.tri _ _ _)

#print axioms retain
#print axioms residual
end
end GrowthFront
