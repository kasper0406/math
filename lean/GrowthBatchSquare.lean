import GrowthBatchCube

/-! Three cyclic instances turn arbitrary independent rectangular
multiplication into independent square multiplication. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α β I J K A B C ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [Fintype β]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [Fintype ρ]

def rename (r : β ≃ α) (x : A ≃ I) (y : B ≃ J) (z : C ≃ K) (u : Many 𝕜 α I J K) :
    Many 𝕜 β A B C :=
  ⟨along (r.prodCongr (x.prodCongr y)) u.x,along (r.prodCongr (y.prodCongr z)) u.y,
    along (r.prodCongr (z.prodCongr x)) u.z⟩

theorem cost_rename (r : β ≃ α) (x : A ≃ I) (y : B ≃ J) (z : C ≃ K)
    (u : ρ → Many 𝕜 α I J K) :
    growth (rename r x y z ∘ u) = growth u := by
  simp only [growth,mass,Function.comp_apply,rename,norm_along]

def spin (I J K : Type) : (I × J × K) ≃ (J × K × I) where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Cube (A : Type) := A × A × A
abbrev Box (I J K : Type) := I × J × K

def cube (u : ρ → Many 𝕜 α I J K) :
    Cube ρ → Many 𝕜 (Cube α) (Box I J K) (Box I J K) (Box I J K) :=
  rename (Equiv.refl _) (Equiv.refl _) (spin I J K) (spin K I J).symm ∘
    fuse u (fuse (turn ∘ u) (turn ∘ (turn ∘ u)))

theorem cost_cube (u : ρ → Many 𝕜 α I J K) :
    growth (cube u) = (growth u)^3 := by
  simp only [cube,cost_rename,cost_fuse,cost_turn]
  ring

variable [DecidableEq α] [DecidableEq β] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype α] [Fintype β] [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C] in
theorem Independent.rename {u : ρ → Many 𝕜 α I J K} (hu : Independent u)
    (r : β ≃ α) (x : A ≃ I) (y : B ≃ J) (z : C ≃ K) :
    Independent (GrowthBatch.rename r x y z ∘ u) := by
  rintro a b c ⟨i,j⟩ ⟨j',k⟩ ⟨k',i'⟩
  have he : value (GrowthBatch.rename r x y z ∘ u) ((),(),()) ((a,i,j),(b,j',k),c,k',i') =
      value u ((),(),()) ((r a,x i,y j),(r b,y j',z k),r c,z k',x i') := by
    rw [value_apply,value_apply]
    rfl
  rw [he,hu]
  simp only [matrix,Equiv.apply_eq_iff_eq]

omit [Fintype α] [Fintype I] [Fintype J] [Fintype K] in
theorem Independent.cube {u : ρ → Many 𝕜 α I J K} (hu : Independent u) :
    Independent (GrowthBatch.cube u) :=
  (hu.fuse (hu.turn.fuse hu.turn.turn)).rename _ _ _ _

/-- An M-copy rectangular formula with R products and cost G feeds
any outer square multiplication formula on M³ products at cost H.
The result uses R³ products and has cost at most G³ H / M³. -/
theorem square [AddGroup α] (u : ρ → Many 𝕜 α I J K) (hu : Independent u)
    (v : Cube α → MM 𝕜 A A A) (hv : Correct v) :
    ∃ w : Cube ρ → MM 𝕜 (Box I J K × A) (Box I J K × A) (Box I J K × A),
      Correct w ∧ (Fintype.card α : ℝ)^3 * growth w ≤ (growth u)^3 * growth v := by
  obtain ⟨w,hw,hg⟩ := composeMM (cube u) hu.cube v hv
  refine ⟨w,hw,?_⟩
  rw [cost_cube] at hg
  simpa only [Cube,Fintype.card_prod,Nat.cast_mul,pow_succ,pow_zero,one_mul,mul_assoc] using hg

#print axioms square
end
end GrowthBatch
