import GrowthLensTurn

/-! Any coupling between two paired-input frames that represents the
target covariance must be spread over many ordered pairs. -/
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

omit [Fintype τ] [Fintype σ] in
theorem size (t : τ) (s : σ) (x : 𝕜) :
    ‖x • pair B G t s‖ * ‖twist C F s t‖ ≤ ‖x‖ := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (by positivity) (twist_le _ _ _ _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pair_le _ _ _ _))

theorem stable (H : Matrix τ σ 𝕜) :
    n^4 ≤ ‖T*Tᴴ - Y*H*Zᴴ‖^2 + ∑ p : τ × σ, min 1 (2 * ‖H p.1 p.2‖) := by
  rw [show n^4 = (Fintype.card D : ℝ) by simp only [Double,Fintype.card_prod,Nat.cast_mul]; ring,
    ← turn_residual,expand]
  refine (robust (fun p : τ × σ => H p.1 p.2 • pair B G p.1 p.2)
    (fun p => twist C F p.2 p.1)).trans ?_
  gcongr with p
  linarith only [pairing (H p.1 p.2 • pair B G p.1 p.2) (twist C F p.2 p.1),
    size B C F G p.1 p.2 (H p.1 p.2)]

theorem rigid (H : Matrix τ σ 𝕜) (S : Finset (τ × σ))
    (h : ∀ t s, (t,s) ∉ S → H t s = 0) :
    n^4 ≤ ‖T*Tᴴ - Y*H*Zᴴ‖^2 + S.card := by
  apply (stable B C F G H).trans
  apply add_le_add le_rfl
  calc
    _ = ∑ p ∈ S, min 1 (2 * ‖H p.1 p.2‖) :=
      (sum_subset (subset_univ S) fun p _ hp => by simp [h p.1 p.2 hp]).symm
    _ ≤ ∑ _p ∈ S, (1:ℝ) := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem clip (H : Matrix τ σ 𝕜) (h : Y*H*Zᴴ = T*Tᴴ) :
    n^4 ≤ ∑ p : τ × σ, min 1 ‖H p.1 p.2‖ := by
  have he := expand B C F G H
  rw [h,turn_target] at he
  rw [show n^4 = (Fintype.card D : ℝ) by simp only [Double,Fintype.card_prod,Nat.cast_mul]; ring]
  refine (GrowthSpread.clip (fun p : τ × σ => H p.1 p.2 • pair B G p.1 p.2)
    (fun p => twist C F p.2 p.1) he.symm).trans ?_
  exact sum_le_sum fun p _ => min_le_min le_rfl (size B C F G _ _ _)

theorem cross (W : Matrix τ (ι × ι) 𝕜) (V : Matrix σ (ι × ι) 𝕜)
    (hw : Y * W = T) (hv : Z * V = T) :
    n^4 ≤ ∑ p : τ × σ, min 1 ‖(W*Vᴴ) p.1 p.2‖ := by
  apply clip B C F G
  rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hw,hv]

theorem coupled (W : Matrix τ (ι × ι) 𝕜) (V : Matrix σ (ι × ι) 𝕜)
    (hw : Y * W = T) (hv : Z * V = T) (H : Matrix τ σ 𝕜) (S : Finset (τ × σ))
    (h : ∀ t s, (t,s) ∉ S → H t s = 0) :
    n^4 ≤ ‖Y * (W*Vᴴ-H) * Zᴴ‖^2 + S.card := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Y W Vᴴ,Matrix.mul_assoc (Y*W),
    ← conjTranspose_mul,hw,hv]
  exact rigid B C F G H S h

#print axioms stable
#print axioms rigid
#print axioms cross
#print axioms coupled
end
end GrowthLens
