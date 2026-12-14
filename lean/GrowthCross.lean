import GrowthMixedTrace
import GrowthCommon

/-! The mixed six-cycle trace is the ordinary bilinear trace pairing
of two coefficient operators. Its cancellation cost is gauge invariant. -/
namespace GrowthCross
open GrowthExact GrowthTurn GrowthGauge GrowthCut Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜

omit [DecidableEq ι] in
theorem pair_trace (A B C X Y Z : M) :
    (term A B C * term X Y Z).trace = (Y * C * X * B * Z * A).trace := by
  let e : (ι × ι × ι × ι × ι × ι) ≃ (ι × ι × ι × ι × ι × ι) :=
    ⟨fun ⟨i,j,k,l,m,p⟩ => (m,i,p,j,l,k),fun ⟨m,i,p,j,l,k⟩ => (i,j,k,l,m,p),
      fun _ => rfl,fun _ => rfl⟩
  let f := fun (q : ι × ι × ι × ι × ι × ι) =>
    match q with
    | (i,j,k,l,m,p) => A i m * (B j p * C k l) * (X l j * (Y m k * Z p i))
  let g := fun (q : ι × ι × ι × ι × ι × ι) =>
    match q with
    | (m,i,p,j,l,k) => Y m k * C k l * X l j * B j p * Z p i * A i m
  have he : ∑ q, f q = ∑ q, g q := by
    refine Fintype.sum_equiv e f g ?_
    rintro ⟨i,j,k,l,m,p⟩
    simp [f,g,e]
    ring
  simpa only [f,g,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    term_apply,Finset.sum_mul] using he

variable (A B C : τ → Matrix ι ι 𝕜)
omit [Fintype τ] in
theorem common (w : Wires ι 𝕜) (s t : τ) :
    crossing (fun i => w.x * A i * w.y⁻¹) (fun i => w.y * B i * w.z⁻¹)
      (fun i => w.z * C i * w.x⁻¹) s t = crossing A B C s t := by
  rw [crossing, crossing, ← pair_trace, ← pair_trace]
  change RCLike.re (changed w (A s) (B s) (C s) * changed w (A t) (B t) (C t)).trace = _
  rw [conjugate,conjugate]
  let X := w.x ⊗ₖ (w.y ⊗ₖ w.z)
  let Y := w.x⁻¹ ⊗ₖ (w.y⁻¹ ⊗ₖ w.z⁻¹)
  have he : Y * X = 1 := by
    rw [show Y = _ from rfl,show X = _ from rfl,← mul_kronecker_mul,← mul_kronecker_mul,
      nonsing_inv_mul _ w.hx,nonsing_inv_mul _ w.hy,nonsing_inv_mul _ w.hz,
      one_kronecker_one,one_kronecker_one]
  change RCLike.re ((X * _ * Y) * (X * _ * Y)).trace = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (X * _) Y X,he,
    Matrix.mul_one,Matrix.mul_assoc X,trace_mul_cycle,he,Matrix.one_mul]

omit [Fintype τ] in
theorem pair_bound (s t : τ) :
    |crossing A B C s t| ≤ growth (A s) (B s) (C s) * growth (A t) (B t) (C t) := by
  rw [crossing,← pair_trace,growth,growth,← term_norm,← term_norm]
  exact abs_le.mpr ⟨by
    have h := trace_bound (-(term (A s) (B s) (C s))) (term (A t) (B t) (C t))
    rw [Matrix.neg_mul,trace_neg,map_neg,norm_neg] at h
    linarith only [h],trace_bound _ _⟩

theorem cancellation_common [DecidableEq τ] (w : Wires ι 𝕜) :
    cancellation (fun i => w.x * A i * w.y⁻¹) (fun i => w.y * B i * w.z⁻¹)
      (fun i => w.z * C i * w.x⁻¹) = cancellation A B C := by
  simp only [cancellation,common A B C w]

omit [DecidableEq ι] in
theorem pair_cost [DecidableEq τ] {s t : τ} (hst : s ≠ t) :
    -crossing A B C s t ≤ cancellation A B C := by
  apply (le_max_right 0 _).trans
  apply le_trans (single_le_sum (f := fun i => max 0 (-crossing A B C s i))
    (fun _ _ => le_max_left _ _) (mem_erase.mpr ⟨hst.symm,mem_univ t⟩))
  exact single_le_sum (f := fun j => ∑ i ∈ univ.erase j, max 0 (-crossing A B C j i))
    (fun _ _ => sum_nonneg fun _ _ => le_max_left _ _) (mem_univ s)

theorem cancellation_limit [DecidableEq τ]
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Fintype.card ι : ℝ)^3 + 2 * cancellation A B C ≤
      (∑ t, growth (A t) (B t) (C t)) ^ 2 := by
  rw [← cross_total A B C hid,cancellation,sq,Finset.sum_mul,Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [Finset.mul_sum univ]
  have he := sum_le_sum (s := univ) (fun t _ => pair_bound A B C s t)
  apply le_trans _ he
  let f := fun t => max 0 (-crossing A B C s t)
  have hs : ∑ t ∈ univ.erase s, f t ≤ ∑ t, f t :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => le_max_left _ _)
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  unfold f
  rcases le_total 0 (crossing A B C s t) with h|h
  · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
    simp
  · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
    linarith

#print axioms pair_trace
#print axioms cancellation_common
#print axioms cancellation_limit
end
end GrowthCross
