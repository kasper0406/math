import GrowthSpreadNextRank

/-! A rank-r partial product has r labels that remain jointly independent
on the two sides. The minor step is the usual Cauchy–Binet argument
expressed via coefficients of the characteristic polynomial. -/
namespace GrowthSpreadNext
open Matrix GrowthTurn GrowthExact GrowthDual GrowthRepair Finset Module
open scoped Matrix.Norms.Frobenius
noncomputable section

section Algebra
variable {K : Type*} [Field K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem compress_rank (Z : Matrix I I K) :
    ∃ (L : Matrix (Fin Z.rank) I K) (H : Matrix I (Fin Z.rank) K), L*Z*H=1 := by
  obtain ⟨V,U,e,_,_,he⟩ := Z.exists_rank_normal_form
  let f : Fin Z.rank → I := fun i => e.symm (Sum.inl i)
  refine ⟨V.submatrix f id, U.submatrix id f,?_⟩
  have hx := congrArg (fun D : Matrix I I K => D.submatrix f f) he
  rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
    Matrix.submatrix_mul _ _ f id id Function.bijective_id] at hx
  refine hx.trans ?_
  ext i j
  simp [f]

open Polynomial in
theorem principal [DecidableEq J] (F : Matrix I J K) (G : Matrix J I K)
    (he : F*G=1) :
    ∃ S : Finset J, S.card = Fintype.card I ∧
      ((G*F).submatrix (Subtype.val : S → J) (Subtype.val : S → J)).det ≠ 0 := by
  have hk : Fintype.card I ≤ Fintype.card J := by
    simpa only [he,Matrix.rank_one] using
      (Matrix.rank_mul_le_left F G).trans (Matrix.rank_le_card_width F)
  have hc : (G*F).charpoly.coeff (Fintype.card J-Fintype.card I) ≠ 0 := by
    rw [Matrix.charpoly_mul_comm_of_le _ _ hk,he,Matrix.charpoly_one,
      Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl, Nat.sub_self,coeff_zero_eq_eval_zero]
    simp
  rw [Matrix.charpoly_coeff_eq_sum_minors _ _ hk] at hc
  obtain ⟨S,hS,h⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
  exact ⟨S,(mem_powersetCard.mp hS).2,h⟩

theorem common_subset [DecidableEq J] (F : Matrix I J K) (G : Matrix J I K) :
    ∃ S : Finset J, S.card = (F*G).rank ∧
      (F.submatrix id (Subtype.val : S → J) * G.submatrix (Subtype.val : S → J) id).rank =
        S.card := by
  obtain ⟨L,H,he⟩ := compress_rank (F*G)
  have hh : (L*F)*(G*H) = 1 := by simpa only [Matrix.mul_assoc] using he
  obtain ⟨S,hS,hd⟩ := principal (L*F) (G*H) hh
  refine ⟨S,by rwa [Fintype.card_fin] at hS,?_⟩
  let f := F.submatrix id (Subtype.val : S → J)
  let g := G.submatrix (Subtype.val : S → J) id
  have hu : (g*H*(L*f)).det ≠ 0 := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul G H _ id _ Function.bijective_id,
      Matrix.submatrix_mul L F _ id _ Function.bijective_id] at hd
    exact hd
  let Z := g*H*(L*f)
  have hz : (Z*Z).rank = S.card := by
    rw [Matrix.rank_of_det_ne_zero (by rw [Matrix.det_mul]; exact mul_ne_zero hu hu),
      Fintype.card_coe]
  have hw : Z*Z = g*H*L*(f*g)*(H*L*f) := by
    unfold Z; simp only [Matrix.mul_assoc]
  rw [hw] at hz
  change (f*g).rank = _
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
      (Fintype.card_coe S))
  · exact hz.ge.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end Algebra


variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (A B C : τ → Matrix ι ι 𝕜) (P : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "n" => (Fintype.card ι : ℝ)
local notation "R" => (Fintype.card τ : ℝ)
local notation "γ" => (∑ t, weights A B C t)
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜

omit [Fintype τ] in
theorem extract (J : Finset τ) :
    ∃ S : Finset τ, S ⊆ J ∧ S.card = (part A B C P J).rank ∧
      (part A B C P S).rank = S.card := by
  obtain ⟨T,ht,hr⟩ := common_subset (P * primal A J) (dual B C J)
  let S := T.image (Subtype.val : J → τ)
  have hc : S.card = T.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨S,?_,hc.trans ht,?_⟩
  · intro t h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact u.property
  · rw [hc,← hr]
    apply congrArg Matrix.rank
    ext x y
    rw [part,Matrix.mul_apply,Matrix.mul_apply]
    let f : τ → 𝕜 := fun t => (∑ i : ι × ι, P x i * A t i.1 i.2) * (B t*C t) y.2 y.1
    change (∑ t : S, f t) = ∑ t : T, f t.val.val
    rw [Finset.sum_coe_sort S f,Finset.sum_coe_sort T (fun t : J => f t)]
    exact Finset.sum_image (s:=T) (f:=f) (g:=Subtype.val) (Subtype.val_injective.injOn)

omit [Fintype τ] [DecidableEq τ] [DecidableEq ι] in
theorem full_ranks {S : Finset τ} (h : (part A B C P S).rank = S.card) :
    (primal A S).rank = S.card ∧ (dual B C S).rank = S.card ∧
      (P*primal A S).rank = S.card := by
  obtain ⟨ha,hb,_⟩ := rank_bounds A B C P S
  rw [h] at ha hb
  refine ⟨le_antisymm ?_ ha,le_antisymm ?_ hb,le_antisymm ?_ (h.ge.trans
    (Matrix.rank_mul_le_left _ _))⟩
  · simpa only [Fintype.card_coe] using (Matrix.rank_le_card_width (primal A S))
  · simpa only [Fintype.card_coe] using (Matrix.rank_le_card_height (dual B C S))
  · simpa only [Fintype.card_coe] using (Matrix.rank_le_card_width (P*primal A S))

/-- The selected labels have full column rank on the original first
factor, full column rank on the projected first factor, and full row
rank on the original products of the other two factors. -/
theorem independent (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n)
    {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 1024*b*γ^2*R ≤ n^9) (he : d*R+c*γ ≤ n^3/8) :
    ∃ P : U, Pᴴ=P ∧ P*P=P ∧ 3*n^2/4 ≤ RCLike.re P.trace ∧
      ∃ S : Finset τ, S ⊆ witnesses A B C P b c d ∧ n^8 ≤ 16*γ^2*S.card ∧
        (primal A S).rank = S.card ∧ (dual B C S).rank = S.card ∧
          (P*primal A S).rank = S.card := by
  obtain ⟨Q,hq,hi,htr,_,_,hr⟩ := spread A B C hid hn hb hc hd hs he
  obtain ⟨S,hs,hc,hu⟩ := extract A B C Q (witnesses A B C Q b c d)
  exact ⟨Q,hq,hi,htr,S,hs,by rw [hc]; exact hr,full_ranks A B C Q hu⟩

#print axioms common_subset
#print axioms independent
end
end GrowthSpreadNext
