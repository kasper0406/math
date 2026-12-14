import GrowthBatchCompose

/-! Exact rectangular multiplication, with and without independent copies. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev MM (𝕜 I J K : Type) := Atom 𝕜 (I × J) (J × K) (K × I)
abbrev Many (𝕜 α I J K : Type) := Inner 𝕜 α (I × J) (J × K) (K × I)

variable {α β I J K A B C ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [Fintype ρ]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def matrix (x : I × J) (y : J × K) (z : K × I) : 𝕜 :=
  if x.1 = z.2 ∧ x.2 = y.1 ∧ y.2 = z.1 then 1 else 0

def Correct (v : ρ → MM 𝕜 I J K) : Prop :=
  ∀ x y z, value v ((),(),()) (x,y,z) = matrix x y z

def Independent (w : ρ → Many 𝕜 α I J K) : Prop := Copies w matrix

/-- Reindex a coefficient row by an arbitrary bijection. -/
def along (e : A ≃ I) (x : Row 𝕜 I) : Row 𝕜 A := Matrix.of fun _ a => x () (e a)

omit [DecidableEq A] [DecidableEq I] in
theorem norm_along (e : A ≃ I) (x : Row 𝕜 I) : ‖along e x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique,along,Matrix.of_apply]
  exact Equiv.sum_comp e (fun i => ‖x () i‖^2)

def weave (I J A B : Type) : ((I × A) × J × B) ≃ ((I × J) × A × B) where
  toFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  invFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rearrange (v : Atom 𝕜 ((I × J) × A × B) ((J × K) × B × C) ((K × I) × C × A)) :
    MM 𝕜 (I × A) (J × B) (K × C) :=
  ⟨along (weave _ _ _ _) v.x,along (weave _ _ _ _) v.y,along (weave _ _ _ _) v.z⟩

omit [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem rearrange_apply (v : ρ → Atom 𝕜 ((I × J) × A × B)
    ((J × K) × B × C) ((K × I) × C × A))
    (i i' : I) (j j' : J) (k k' : K) (a a' : A) (b b' : B) (c c' : C) :
    value (rearrange ∘ v) ((),(),()) (((i,a),j,b),((j',b'),k,c),(k',c'),i',a') =
      value v ((),(),()) (((i,j),a,b),((j',k),b',c),(k',i'),c',a') := by
  rw [value_apply,value_apply]
  rfl

/-- Insert an exact outer multiplication formula into a full independent
sum. The inner product count is unchanged. -/
theorem composeMM [AddGroup α] (w : ρ → Many 𝕜 α I J K) (hw : Independent w)
    (u : α → MM 𝕜 A B C) (hu : Correct u) :
    ∃ v : ρ → MM 𝕜 (I × A) (J × B) (K × C), Correct v ∧
      (Fintype.card α : ℝ) * growth v ≤ growth w * growth u := by
  obtain ⟨v,hv,hg⟩ := compose w matrix hw u
  refine ⟨rearrange ∘ v,?_,?_⟩
  · rintro ⟨⟨i,a⟩,j,b⟩ ⟨⟨j',b'⟩,k,c⟩ ⟨⟨k',c'⟩,i',a'⟩
    rw [rearrange_apply,hv,hu]
    simp only [matrix,Prod.mk.injEq]
    split_ifs <;> simp_all
  · simpa only [growth,mass,Function.comp_apply,rearrange,norm_along] using hg

#print axioms composeMM
end
end GrowthBatch
