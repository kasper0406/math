import GrowthCrossWalshGauge
import GrowthCrossWalshSize

/-! Any exact repair appended to the rotated Latin list costs at
least twice the missing number of elementary products. Equality is
attainable if the number of terms in the repair is unrestricted. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι × ι
local notation "T" => J × ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "L" => Matrix (ι × ι × ι) (ι × ι × ι) ℂ

variable [AddCommGroup ι] (s : J → ι) (D : Matrix ι ι ℂ)

theorem repair_lower (hD : Frame D) (hs : Function.Injective s) (hm : m ≤ n)
    (X Y Z : τ → M) (he : ∑ t, term (X t) (Y t) (Z t) = gap D s) :
    2 * (n^3 - (Fintype.card T:ℝ)) ≤ ∑ t, growth (X t) (Y t) (Z t) := by
  have hh := congrArg (turn D) he
  rw [turn_sum,turn_gap D s hD hs] at hh
  have ht := lower (fun t => undo D (X t)) (fun t => undo D (Y t)) (fun t => undo D (Z t))
    (residual s) hh
  rw [residual_mass s hs hm] at ht
  simpa only [growth,isometry D hD] using ht

theorem repair_upper (hD : Frame D) (hs : Function.Injective s) (hm : m ≤ n) :
    ∃ X Y Z : I → M, (∑ t, term (X t) (Y t) (Z t)) = gap D s ∧
      ∑ t, growth (X t) (Y t) (Z t) = 2 * (n^3 - (Fintype.card T:ℝ)) := by
  have ht : Frame Dᵀ := by
    refine ⟨?_,?_,fun i j => hD.level j i⟩
    · rw [transpose_transpose,columns D hD]
    rw [transpose_transpose,← hD.real,conjTranspose_conjTranspose]
  obtain ⟨he,hc⟩ := upper (residual s)
  rw [← turn_gap D s hD hs] at he
  have hh := congrArg (turn Dᵀ) he
  rw [turn_sum,turn_inverse D hD] at hh
  refine ⟨fun i => undo Dᵀ (left (residual s) i),fun i => undo Dᵀ (mid i),
    fun i => undo Dᵀ (right i),hh,?_⟩
  rw [← residual_mass s hs hm,← hc]
  simp only [growth,isometry Dᵀ ht]

#print axioms repair_lower
#print axioms repair_upper
end
end GrowthCross.Walsh
