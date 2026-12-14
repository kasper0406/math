import GrowthSpillTest

/-! Exactness survives projection on the first two coefficient spaces
as a product of two orthogonal projections on the folded matrix. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)

def total (P Q : U) : W :=
  ∑ t, piece (applyP P (A t)) (applyP Q (B t)) (C t)

theorem split (D : τ → M) (P Q : U) :
    total A B C P Q = total A B D P Q + total A B (C-D) P Q := by
  simp only [total,Pi.sub_apply,piece,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,
    add_sub_cancel]

theorem rank_total (P Q : U) :
    ((total A B C P Q).rank : ℝ) ≤ ∑ t, ((C t).rank:ℝ) := by
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact (rank_sum _ univ).trans (sum_le_sum fun t _ => piece_rank _ _ _)

include hid in
theorem entire (P Q : U) : total A B C P Q = liftL P * liftR Q := by
  have he : ∑ t, piece (A t) (B t) (C t) = 1 := by
    ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,p⟩,q⟩ : 1
    have hu := congrArg (fun T => T (i,p,k) (l,j,q)) hid
    simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at hu
    simp only [Matrix.sum_apply,entry,hu,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> grind
  unfold total
  simp only [← action,← Finset.sum_mul,← Finset.mul_sum,he,Matrix.mul_one]

include hid in
theorem kept (P Q : U) (hp : Proj P) (hq : Proj Q) :
    n * (RCLike.re P.trace + RCLike.re Q.trace - n^2) ≤ RCLike.re (total A B C P Q).trace := by
  have hu := retain A B C P Q 1 hid hp hq identity
  rw [trace_one,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul] at hu
  simp only [score,project_one,term_trace] at hu
  rw [total,trace_sum,map_sum]
  simp only [trace_piece]
  linarith

variable (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (he : ∀ t, Small (d t) (C t))

include hd he in
theorem mass (ha : ∀ t, ‖A t‖ ≤ 1) (hb : ∀ t, ‖B t‖ ≤ 1)
    (P Q : U) (hp : Proj P) (hq : Proj Q) :
    RCLike.re (total A B C P Q).trace ≤ ∑ t, d t := by
  rw [total,trace_sum,map_sum]
  exact sum_le_sum fun t _ => ordinary _ _
    ((contract P hp.1 hp.2 _).trans (ha t)) ((contract Q hq.1 hq.2 _).trans (hb t))
    (hd t) (he t)

include hd he in
theorem test (P Q : U) {k : ℝ} (hp : Cap k (P * X d A)) (hq : Cap k (Q * X d B))
    (H : W) (hH : H*H=H) :
    -RCLike.re (H*total A B C P Q).trace ≤ k * ‖H‖^2 := by
  rw [total,Finset.mul_sum,trace_sum,map_sum,← sum_neg_distrib]
  refine le_trans (sum_le_sum fun t _ => negative _ _ _ hH (hd t) (he t)) ?_
  simp only [div_eq_mul_inv,← Finset.sum_mul,sum_add_distrib]
  linarith only [testL A d hd P H hp,testR B d hd Q H hq]

#print axioms entire
#print axioms kept
#print axioms test

end
end GrowthSpill
