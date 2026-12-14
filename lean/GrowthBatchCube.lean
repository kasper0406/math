import GrowthBatchMM

/-! Taking tensor products and cycling the three wires. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α β I J K A B C ρ τ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [Fintype β]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype ρ] [Fintype τ]

def turn (u : Many 𝕜 α I J K) : Many 𝕜 α J K I := ⟨u.y,u.z,u.x⟩

def braid (α β I J A B : Type) :
    ((α × β) × (I × A) × J × B) ≃ ((α × I × J) × β × A × B) where
  toFun p := ((p.1.1,p.2.1.1,p.2.2.1),p.1.2,p.2.1.2,p.2.2.2)
  invFun p := ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1),p.1.2.2,p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def fuseRow (x : Row 𝕜 (α × I × J)) (y : Row 𝕜 (β × A × B)) :
    Row 𝕜 ((α × β) × (I × A) × J × B) :=
  along (braid _ _ _ _ _ _) (Matrix.of fun _ a => x () a.1 * y () a.2)

def fuse (u : ρ → Many 𝕜 α I J K) (v : τ → Many 𝕜 β A B C) (t : ρ × τ) :
    Many 𝕜 (α × β) (I × A) (J × B) (K × C) :=
  ⟨fuseRow (u t.1).x (v t.2).x,fuseRow (u t.1).y (v t.2).y,fuseRow (u t.1).z (v t.2).z⟩

theorem norm_fuse (x : Row 𝕜 (α × I × J)) (y : Row 𝕜 (β × A × B)) :
    ‖fuseRow x y‖ = ‖x‖ * ‖y‖ := by
  rw [fuseRow,norm_along]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [mul_pow,GrowthAlignment.rowSquare,Fintype.sum_unique,Matrix.of_apply,
    Fintype.sum_prod_type,norm_mul,← mul_sum,← sum_mul]

theorem cost_turn (u : ρ → Many 𝕜 α I J K) : growth (turn ∘ u) = growth u := by
  refine sum_congr rfl fun t _ => ?_
  simp only [turn,Function.comp_apply,mass]
  ring

theorem cost_fuse (u : ρ → Many 𝕜 α I J K) (v : τ → Many 𝕜 β A B C) :
    growth (fuse u v) = growth u * growth v := by
  rw [growth,growth,growth,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [fuse,mass,norm_fuse]
  ring

variable [DecidableEq α] [DecidableEq β] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype α] [Fintype I] [Fintype J] [Fintype K] in
theorem Independent.turn {u : ρ → Many 𝕜 α I J K} (hu : Independent u) :
    Independent (GrowthBatch.turn ∘ u) := by
  rintro a b c ⟨j,k⟩ ⟨k',i⟩ ⟨i',j'⟩
  have he : value (GrowthBatch.turn ∘ u) ((),(),()) ((a,j,k),(b,k',i),c,i',j') =
      value u ((),(),()) ((c,i',j'),(a,j,k),b,k',i) := by
    rw [value_apply,value_apply]
    refine sum_congr rfl fun t _ => ?_
    simp only [GrowthBatch.turn,Function.comp_apply]
    ring
  rw [he,hu]
  simp only [matrix]
  split_ifs <;> grind

omit [Fintype α] [Fintype β] [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C] in
theorem Independent.fuse {u : ρ → Many 𝕜 α I J K} {v : τ → Many 𝕜 β A B C}
    (hu : Independent u) (hv : Independent v) :
    Independent (GrowthBatch.fuse u v) := by
  rintro ⟨r,r'⟩ ⟨s,s'⟩ ⟨t,t'⟩ ⟨⟨i,a⟩,j,b⟩ ⟨⟨j',b'⟩,k,c⟩ ⟨⟨k',c'⟩,i',a'⟩
  have he : value (GrowthBatch.fuse u v) ((),(),())
      (((r,r'),(i,a),j,b),((s,s'),(j',b'),k,c),(t,t'),(k',c'),i',a') =
      value u ((),(),()) ((r,i,j),(s,j',k),t,k',i') *
      value v ((),(),()) ((r',a,b),(s',b',c),t',c',a') := by
    rw [value_apply,value_apply,value_apply,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [GrowthBatch.fuse,fuseRow,along,braid,Equiv.coe_fn_mk,Matrix.of_apply]
    ring
  rw [he,hu,hv]
  simp only [matrix,Prod.mk.injEq,← ite_and,ite_mul,mul_ite,mul_zero,zero_mul,one_mul]
  split_ifs <;> grind

#print axioms Independent.fuse
end
end GrowthBatch
