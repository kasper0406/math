import GrowthCross
import GrowthPowerTest
import GrowthLow

/-! A one-leg projection of an exact formula retains the row identities
for signed crossings. Its total trace counts the dimension retained. -/
namespace GrowthSpreadNext
open Matrix GrowthTurn GrowthExact GrowthDual GrowthEigen Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def applyP (P : U) (D : M) : M :=
  Matrix.of fun i j => ∑ v : ι × ι, P (i,j) v * D v.1 v.2

def vec (D : M) : Matrix (ι × ι) Unit 𝕜 := Matrix.of fun ij _ => D ij.1 ij.2

theorem vec_norm (D : M) : ‖vec D‖ = ‖D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare,vec,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_unique]

theorem contract (P : U) (ha : Pᴴ=P) (hi : P*P=P) (D : M) : ‖applyP P D‖ ≤ ‖D‖ := by
  have he : vec (applyP P D) = P * vec D := by ext; rfl
  rw [← vec_norm,he,← vec_norm D]
  exact le_of_sq_le_sq (GrowthFrame.proj_contract P ha hi _) (norm_nonneg _)

omit [DecidableEq ι] in
theorem idem (P : U) (hi : P*P=P) (D : M) : applyP P (applyP P D) = applyP P D := by
  have he (E : M) : vec (applyP P E) = P * vec E := by ext; rfl
  have hw : vec (applyP P (applyP P D)) = vec (applyP P D) := by
    rw [he,he,← Matrix.mul_assoc,hi]
  ext i j
  exact congrArg (fun V => V (i,j) ()) hw

variable (A B C : τ → Matrix ι ι 𝕜) (P : Matrix (ι × ι) (ι × ι) 𝕜)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)

def projected (t : τ) := applyP P (A t)

omit [Fintype τ] in
theorem weight_le (ha : Pᴴ=P) (hi : P*P=P) (t : τ) :
    weights (projected A P) B C t ≤ weights A B C t := by
  unfold weights growth projected
  gcongr
  exact contract P ha hi _

include hid

theorem coefficients (i j k l m p : ι) :
    (∑ t, term (projected A P t) (B t) (C t)) (i,j,k) (l,m,p) =
      if k=p then P (i,m) (l,j) else 0 := by
  have hh (v : ι × ι) := congrArg (fun Z => Z (v.1,j,k) (l,v.2,p)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at hh
  simp only [Matrix.sum_apply,term_apply,projected,applyP,Matrix.of_apply,
    Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,hh]
  by_cases hk : k = p
  · simp [hk,Fintype.sum_prod_type,ite_and,eq_comm (a:=j)]
  · simp [hk]

theorem total :
    ∑ t, RCLike.re (cycle (projected A P) B C t).trace = n * RCLike.re P.trace := by
  have he (t : τ) : (cycle (projected A P) B C t).trace =
      (term (projected A P t) (B t) (C t)).trace := by
    rw [cycle,term_trace,trace_mul_comm]
  simp only [he,← map_sum,← Matrix.trace_sum]
  simp only [Matrix.trace,diag_apply,
    Fintype.sum_prod_type,coefficients A B C P hid,ite_true,sum_const,card_univ,
    map_sum,nsmul_eq_mul,← Finset.mul_sum]
  rw [← RCLike.ofReal_natCast, RCLike.re_ofReal_mul,map_sum]
  simp only [map_sum]

set_option maxHeartbeats 650000 in
theorem pairing (D E F : M) :
    (term D E F * ∑ t, term (projected A P t) (B t) (C t)).trace =
      (applyP P D * (E*F)).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,term_apply,
    coefficients A B C P hid,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,ite_true]
  simp only [applyP,Matrix.of_apply,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]
  let e : (ι × ι × ι × ι × ι) ≃ (ι × ι × ι × ι × ι) :=
    ⟨fun ⟨i,j,k,l,m⟩ => (l,j,i,m,k), fun ⟨l,j,i,m,k⟩ => (i,j,k,l,m),
      fun _ => rfl,fun _ => rfl⟩
  let f := fun z : ι × ι × ι × ι × ι =>
    match z with | (i,j,k,l,m) => D i m * (E j k * F k l) * P (l,j) (i,m)
  let g := fun z : ι × ι × ι × ι × ι =>
    match z with | (l,j,i,m,k) => P (l,j) (i,m) * D i m * (E j k * F k l)
  have he : ∑ z, f z = ∑ z, g z := by
    refine Fintype.sum_equiv e f g ?_
    rintro ⟨i,j,k,l,m⟩
    simp [e,f,g]
    ring
  simpa only [f,g,Fintype.sum_prod_type] using he

theorem row (hi : P*P=P) (s : τ) :
    ∑ t, crossing (projected A P) B C s t = RCLike.re (cycle (projected A P) B C s).trace := by
  have he : applyP P (projected A P s) = projected A P s := idem P hi (A s)
  simp only [crossing,← GrowthCross.pair_trace,← map_sum,← Matrix.trace_sum,
    ← Matrix.mul_sum,pairing A B C P hid,he,cycle]
  rw [trace_mul_comm]

#print axioms total
#print axioms row
end
end GrowthSpreadNext
