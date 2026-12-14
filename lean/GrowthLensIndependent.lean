import GrowthLensGraph
import GrowthSpillChoose

/-! Independent pair selection with an arbitrary forbidden relation. -/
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

def first (p : τ × σ) := unitFactor (B p.1)
def second (p : τ × σ) := Matrix.of fun i j => star (unitFactor (G p.2) i j)

theorem independent (H : Matrix τ σ 𝕜) (h : Y*H*Zᴴ = T*Tᴴ)
    (hit : τ × σ → Prop) (q : τ × σ → ℝ) (hq : ∀ p, 0 ≤ q p)
    (hu : ∀ p, ¬hit p → min 1 ‖H p.1 p.2‖ ≤ q p)
    (m : ℕ) (hm : ∑ p, q p < max (n^2 - m) 0 ^ 2) :
    ∃ J : Finset (τ × σ), J.card = m ∧ (∀ t ∈ J, hit t) ∧
      LinearIndependent 𝕜 (fun p : J => first B p.val) ∧
      LinearIndependent 𝕜 (fun p : J => second G p.val) := by
  apply GrowthSpill.choose_independent
  intro J hJ
  let u := fun (p : τ × σ) (i : ι × ι) => first B p i.1 i.2
  let v := fun (p : τ × σ) (i : ι × ι) => second G p i.1 i.2
  obtain ⟨P,ha,hi,ht,hp⟩ := away u J
  obtain ⟨Q,hb,hj,hs,hq'⟩ := away v J
  let L := P ⊗ₖ Q
  have hl : Lᴴ=L := by unfold L; rw [conjTranspose_kronecker,ha,hb]
  have hi' : L*L=L := by unfold L; rw [← mul_kronecker_mul,hi,hj]
  have htrace : max (n^2 - J.card) 0 * max (n^2 - J.card) 0 ≤ RCLike.re L.trace := by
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
  have hP (p) (hp' : p ∈ J) : applyP P (first B p) = 0 := by
    ext i j
    exact hp p hp' (i,j)
  have hQ (p) (hp' : p ∈ J) : applyP Q (second G p) = 0 := by
    ext i j
    exact hq' p hp' (i,j)
  have hg : ∑ p, q p < ∑ p : τ × σ, f p.1 p.2 := by
    apply hm.trans_le
    rw [sq]
    have hn := max_le_max (sub_le_sub_left (Nat.cast_le.mpr hJ.le : (J.card:ℝ) ≤ m) (n^2))
      (le_refl 0)
    exact (mul_le_mul hn hn (le_max_right _ _) (le_max_right _ _)).trans hf
  obtain ⟨p,_,hpos⟩ := exists_lt_of_sum_lt hg
  have hh : hit p := by
    by_contra hn
    have hc : f p.1 p.2 ≤ min 1 ‖H p.1 p.2‖ := min_le_min le_rfl
      ((mul_le_mul_of_nonneg_right
        (le_of_sq_le_sq (GrowthFrame.proj_contract L hl hi' _) (norm_nonneg _))
        (norm_nonneg _)).trans (size B C F G p.1 p.2 (H p.1 p.2)))
    exact (not_lt.mpr (hc.trans (hu p hn))) hpos
  have hz : L * pair B G p.1 p.2 ≠ 0 := by
    intro heq
    simp [f,Matrix.mul_smul,heq] at hpos
    exact (hq p).not_gt hpos
  refine ⟨p,hh,?_,?_⟩
  · intro hn
    have h0 := GrowthSpill.applyP_span P (first B) J hP hn
    apply hz
    ext ⟨⟨i,j⟩,k⟩ a
    cases a
    rw [pair_mul,Matrix.zero_apply]
    have he := congrArg (fun M => M i j) h0
    exact (congrArg (· * _) he).trans (zero_mul _)
  · intro hn
    have h0 := GrowthSpill.applyP_span Q (second G) J hQ hn
    apply hz
    ext ⟨i,j,k⟩ a
    cases a
    rw [pair_mul,Matrix.zero_apply]
    have he := congrArg (fun M => M j k) h0
    exact (congrArg (_ * ·) he).trans (mul_zero _)

#print axioms independent
end
end GrowthLens
