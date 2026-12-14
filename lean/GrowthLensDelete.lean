import GrowthLensClip
import GrowthLensWindow

/-! Simultaneous deletion of arbitrary rows and columns, charging one
physical dimension per deleted label. -/
namespace GrowthLens
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)

open scoped Kronecker
variable [DecidableEq τ] [DecidableEq σ]

omit [Fintype τ] [Fintype σ] [DecidableEq τ] [DecidableEq σ] in
theorem pair_mul (P Q : Matrix (ι × ι) (ι × ι) 𝕜)
    (t : τ) (s : σ) (i j : ι × ι) :
    ((P ⊗ₖ Q) * pair B G t s) (i,j) () =
      (∑ k : ι × ι, P i k * unitFactor (B t) k.1 k.2) *
      (∑ l : ι × ι, Q j l * star (unitFactor (G s) l.1 l.2)) := by
  simp only [Matrix.mul_apply,Double,Fintype.sum_prod_type,kroneckerMap_apply,pair,
    Matrix.of_apply,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem deletion (H : Matrix τ σ 𝕜) (h : Y*H*Zᴴ = T*Tᴴ)
    (J : Finset τ) (K : Finset σ) :
    max (n^2 - J.card) 0 * max (n^2 - K.card) 0 ≤
      ∑ t ∈ Jᶜ, ∑ s ∈ Kᶜ, min 1 ‖H t s‖ := by
  let u := fun t (i : ι × ι) => unitFactor (B t) i.1 i.2
  let v := fun s (i : ι × ι) => star (unitFactor (G s) i.1 i.2)
  obtain ⟨P,ha,hi,ht,hp⟩ := away u J
  obtain ⟨Q,hb,hj,hs,hq⟩ := away v K
  let L := P ⊗ₖ Q
  have hl : Lᴴ=L := by unfold L; rw [conjTranspose_kronecker,ha,hb]
  have hi' : L*L=L := by unfold L; rw [← mul_kronecker_mul,hi,hj]
  have htrace : max (n^2 - J.card) 0 * max (n^2 - K.card) 0 ≤ RCLike.re L.trace := by
    have hpt := GrowthFrame.rect_trace P
    have hqt := GrowthFrame.rect_trace Q
    rw [ha,hi] at hpt
    rw [hb,hj] at hqt
    rw [hpt,RCLike.ofReal_re,Fintype.card_prod,Nat.cast_mul,← sq] at ht
    rw [hqt,RCLike.ofReal_re,Fintype.card_prod,Nat.cast_mul,← sq] at hs
    unfold L
    rw [trace_kronecker,hpt,hqt,← RCLike.ofReal_mul,RCLike.ofReal_re]
    exact mul_le_mul (max_le ht (sq_nonneg _)) (max_le hs (sq_nonneg _))
      (le_max_right _ _) (sq_nonneg _)
  have he := expand B C F G H
  rw [h,turn_target] at he
  let f := fun t s => min 1 (‖L*(H t s • pair B G t s)‖ * ‖twist C F s t‖)
  have hf := htrace.trans (proj_clip L hl hi' (fun p : τ × σ =>
    H p.1 p.2 • pair B G p.1 p.2) (fun p => twist C F p.2 p.1) he.symm)
  rw [Fintype.sum_prod_type] at hf
  have hz (t s) (hmem : t ∈ J ∨ s ∈ K) : f t s = 0 := by
    have hu : L * pair B G t s = 0 := by
      ext ⟨i,j⟩ a
      cases a
      rw [pair_mul,Matrix.zero_apply]
      rcases hmem with ht | hs
      · exact (congrArg (· * _) (hp t ht i)).trans (zero_mul _)
      · exact (congrArg (_ * ·) (hq s hs j)).trans (mul_zero _)
    simp [f,Matrix.mul_smul,hu]
  apply hf.trans
  calc
    (∑ t, ∑ s, f t s) = ∑ t ∈ Jᶜ, ∑ s ∈ Kᶜ, f t s := by
      symm
      refine Eq.trans (sum_congr rfl fun t _ => sum_subset (subset_univ Kᶜ) fun s _ hs =>
        hz t s (.inr (not_not.mp (fun h => hs (mem_compl.mpr h))))) ?_
      exact sum_subset (subset_univ Jᶜ) fun t _ ht => sum_eq_zero fun s _ =>
        hz t s (.inl (not_not.mp (fun h => ht (mem_compl.mpr h))))
    _ ≤ _ := sum_le_sum fun t _ => sum_le_sum fun s _ => min_le_min le_rfl
      ((mul_le_mul_of_nonneg_right
        (le_of_sq_le_sq (GrowthFrame.proj_contract L hl hi' _) (norm_nonneg _))
        (norm_nonneg _)).trans (size B C F G t s (H t s)))

#print axioms deletion
end
end GrowthLens
