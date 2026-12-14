import GrowthBatchSquare
import GrowthInternalBudget

/-! The full separated multiplication tensor of the Fourier batch
problem is an independent sum of rectangular multiplication tensors. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open GrowthInternal (AtomMM elementary elementary_value)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α ι I J K A ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [Fintype ι]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype ρ]

def leftWire (α ι J K : Type) :
    (α × J × ι × K) ≃ ((α × ι) × J × K) where
  toFun p := ((p.1,p.2.2.1),p.2.1,p.2.2.2)
  invFun p := (p.1.1,p.2.1,p.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rightWire (α ι K I : Type) :
    (α × (ι × K) × I) ≃ ((α × ι) × K × I) where
  toFun p := ((p.1,p.2.1.1),p.2.1.2,p.2.2)
  invFun p := (p.1.1,(p.1.2,p.2.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def collect (u : AtomMM α ι I J K) : Many ℂ α I J (ι × K) :=
  ⟨u.x,along (leftWire _ _ _ _) u.y,along (rightWire _ _ _ _) u.z⟩

theorem cost_collect (u : ρ → AtomMM α ι I J K) : growth (collect ∘ u) = growth u := by
  simp only [growth,mass,Function.comp_apply,collect,norm_along]

variable [DecidableEq α] [DecidableEq ι] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq A]

theorem collected (u : ρ → AtomMM α ι I J K) (hu : value u = value elementary) :
    Independent (collect ∘ u) := by
  rintro a b c ⟨i,j⟩ ⟨j',r,k⟩ ⟨⟨r',k'⟩,i'⟩
  have he : value (collect ∘ u) ((),(),()) ((a,i,j),(b,j',r,k),c,(r',k'),i') =
      value u ((),(),()) ((a,i,j),((b,r),j',k),(c,r'),k',i') := by
    rw [value_apply,value_apply]
    rfl
  rw [he,hu,elementary_value]
  simp only [matrix,Prod.mk.injEq]
  split_ifs <;> grind

/-- This needs the full output tensor identity, not only the matched
cyclic equations used by the local lower bound. -/
theorem separated [AddGroup α] (u : ρ → AtomMM α ι I J K) (hu : value u = value elementary)
    (v : Cube α → MM ℂ A A A) (hv : Correct v) :
    ∃ w : Cube ρ → MM ℂ (Box I J (ι × K) × A) (Box I J (ι × K) × A)
        (Box I J (ι × K) × A), Correct w ∧
      (Fintype.card α : ℝ)^3 * growth w ≤ (growth u)^3 * growth v := by
  obtain ⟨w,hw,hg⟩ := square (collect ∘ u) (collected u hu) v hv
  rw [cost_collect] at hg
  exact ⟨w,hw,hg⟩
#print axioms separated
end
end GrowthBatch
