import GrowthSpill

/-! Spectral truncation weighted by the individual approximation errors. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable (A : τ → Matrix ι ι 𝕜) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)

include hd in
theorem clip (ha : ∀ t, ‖A t‖ ≤ 1) {k : ℝ} (hk : 0 < k) :
    ∃ P : U, Proj P ∧ n^2 - (∑ t, d t)/k ≤ RCLike.re P.trace ∧ Cap k (P * X d A) := by
  let T := X d A
  have he : RCLike.re (T*Tᴴ).trace ≤ ∑ t, d t := by
    rw [rect_trace,RCLike.ofReal_re, rowSquare, sum_comm]
    apply sum_le_sum
    intro t _
    simp only [T,X,of_apply,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,Real.sq_sqrt (hd t),
      ← Finset.mul_sum,Fintype.sum_prod_type,← rowSquare]
    exact mul_le_of_le_one_right (hd t) (pow_le_one₀ (norm_nonneg _) (ha t))
  have hp := posSemidef_self_mul_conjTranspose T
  have ha' := GrowthSpectral.low_adj hp k
  refine ⟨_,⟨ha',GrowthSpectral.low_idem hp k⟩,?_,?_⟩
  · have hh := (GrowthSpectral.high_trace_le hp k).trans he
    change n^2 - _ ≤ RCLike.re (1-GrowthSpectral.high hp k).trace
    rw [trace_sub,map_sub,trace_one,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul]
    have hu := (le_div_iff₀' hk).mpr hh
    linarith
  · unfold Cap
    rw [conjTranspose_mul,ha',← Matrix.mul_assoc,Matrix.mul_assoc _ (X d A)]
    exact GrowthSpectral.low_cap_one hp k hk.le

def spreadL (H : W) : Matrix (((ι × ι) × ι) × ι) (ι × ι) 𝕜 :=
  of fun y x => H y.1 (x,y.2)

def spreadR (H : W) : Matrix (((ι × ι) × ι) × ι) (ι × ι) 𝕜 :=
  of fun y x => H ((y.2,x.1),x.2) y.1

theorem normL (H : W) : ‖spreadL H‖^2 = ‖H‖^2 := by
  simp only [rowSquare,spreadL,of_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem normR (H : W) : ‖spreadR H‖^2 = ‖H‖^2 := by
  rw [rowSquare,rowSquare,sum_comm (s := (univ : Finset ((ι × ι) × ι)))
    (f := fun x y => ‖H x y‖^2)]
  simp only [spreadR,of_apply,Fintype.sum_prod_type]

omit [DecidableEq ι] [Fintype τ] in
theorem xentry (P : U) (t : τ) (u : ι × ι) :
    (P * X d A) u t = (Real.sqrt (d t) : 𝕜) * applyP P (A t) u.1 u.2 := by
  simp only [Matrix.mul_apply,GrowthFrame.X,of_apply,applyP,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hd in
theorem testL (P : U) (H : W) {k : ℝ} (hk : Cap k (P * X d A)) :
    ∑ t, d t * ‖H * col (applyP P (A t))‖^2 ≤ k*‖H‖^2 := by
  have he := rightAction hk (spreadL H)
  rw [normL,rowSquare,sum_comm] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun t _ => ?_
  rw [rowSquare, Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hw : (spreadL H * (P * X d A)) (x,i) t =
      (Real.sqrt (d t) : 𝕜) * (H * col (applyP P (A t))) x i := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [xentry,spreadL,col,of_apply,Fintype.sum_prod_type,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hw,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,Real.sq_sqrt (hd t)]

include hd in
theorem testR (P : U) (H : W) {k : ℝ} (hk : Cap k (P * X d A)) :
    ∑ t, d t * ‖row (applyP P (A t)) * H‖^2 ≤ k*‖H‖^2 := by
  have he := rightAction hk (spreadR H)
  rw [normR,rowSquare,sum_comm] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun t _ => ?_
  rw [rowSquare,sum_comm,Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hw : (spreadR H * (P * X d A)) (x,i) t =
      (Real.sqrt (d t) : 𝕜) * (row (applyP P (A t)) * H) i x := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [xentry,spreadR,row,of_apply,Fintype.sum_prod_type,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true,Finset.mul_sum,← ite_sum_zero]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [hw,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,Real.sq_sqrt (hd t)]

#print axioms testL
#print axioms testR
#print axioms clip

end
end GrowthSpill
