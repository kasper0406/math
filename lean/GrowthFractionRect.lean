import GrowthFractionLaw

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u : τ → I → 𝕜)
open Submodule
local notation "N" => (Fintype.card I : ℝ)

open scoped Kronecker
open LinearMap in
theorem trace_rank (P : Matrix I I 𝕜) (h : P*P=P) : P.trace = (P.rank:𝕜) := by
  let b := Pi.basisFun 𝕜 I
  have hp : IsIdempotentElem (Matrix.toLin b b P) := by
    change ((Matrix.toLin b b P) ∘ₗ (Matrix.toLin b b P)) = _
    rw [← Matrix.toLin_mul b b b,h]
  rw [← Matrix.trace_toLin_eq P b,hp.isProj_range.trace,rank_eq_finrank_range_toLin P b b]

omit [Fintype τ] [DecidableEq τ] in
theorem retain (s : Finset τ) :
    ∃ P : Matrix I I 𝕜, P*P=P ∧ RCLike.re P.trace = dim u s ∧
      ∀ t ∈ s, P *ᵥ u t = u t := by
  obtain ⟨P,_,hi,he,hp⟩ := kernel u s
  refine ⟨1-P,?_,?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  · rw [trace_sub,map_sub,trace_one,RCLike.natCast_re,he]; ring
  · intro t h
    rw [sub_mulVec,one_mulVec,hp t h,sub_zero]

omit [Fintype τ] [DecidableEq τ] [DecidableEq I] in
theorem dim_bound (s : Finset τ) (P : Matrix I I 𝕜)
    (h : ∀ t ∈ s, P *ᵥ u t = u t) : dim u s ≤ (P.rank:ℝ) := by
  unfold dim space
  rw [rank]
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨u t,h t ht⟩

omit [Fintype τ] [DecidableEq τ] in
theorem rectangle (v : τ → I → 𝕜) (s : Finset τ) :
    dim (fun t (i : I × I) => u t i.1 * v t i.2) s ≤ dim u s * dim v s := by
  obtain ⟨P,hi,he,hp⟩ := retain u s
  obtain ⟨Q,hj,hf,hq⟩ := retain v s
  have h : (P ⊗ₖ Q)*(P ⊗ₖ Q) = P ⊗ₖ Q := by rw [← mul_kronecker_mul,hi,hj]
  apply (dim_bound _ s (P ⊗ₖ Q) ?_).trans_eq
  · rw [← he,← hf,← RCLike.natCast_re (K:=𝕜) (P ⊗ₖ Q).rank,← trace_rank _ h,
      trace_kronecker,trace_rank _ hi,trace_rank _ hj,← Nat.cast_mul,RCLike.natCast_re,
      RCLike.natCast_re,RCLike.natCast_re,Nat.cast_mul]
  · intro t ht
    funext i
    have hu := congrFun (hp t ht) i.1
    have hv := congrFun (hq t ht) i.2
    conv_rhs => rw [← hu,← hv]
    obtain ⟨i,j⟩ := i
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open GrowthLens GrowthSpread GrowthChord GrowthExact GrowthAlignment GrowthSpreadNext
omit [DecidableEq τ] in
theorem subspaces {σ : Type} [Fintype σ] {B : τ → Matrix I I 𝕜} {G : σ → Matrix I I 𝕜}
    {p c : τ × σ → ℝ} (h : Law (vectors B G) c p) (s : Finset (τ × σ)) :
    N^4 * ∑ i ∈ s, p i ≤
      dim (fun i : τ × σ => fun x : I × I => unitFactor (B i.1) x.1 x.2) s *
      dim (fun i : τ × σ => fun x : I × I => star (unitFactor (G i.2) x.1 x.2)) s := by
  have he : N^4 = (Fintype.card (Double I):ℝ) := by
    simp only [Double,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [he]
  exact (h.2.2 s).trans (rectangle (fun i : τ × σ => fun x : I × I => unitFactor (B i.1) x.1 x.2)
    (fun i : τ × σ => fun x : I × I => star (unitFactor (G i.2) x.1 x.2)) s)

#print axioms subspaces
#print axioms rectangle

end
end GrowthFraction
