import GrowthVolumeExact

/-! Controlling local maps after independent spectral truncation. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthLow GrowthAlignment GrowthSpectral Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def mass (x : I → 𝕜) : ℝ := ∑ i, ‖x i‖ ^ 2
def Bound (a : ℝ) (X : Matrix K I 𝕜) := ∀ x, mass (X *ᵥ x) ≤ a * mass x

theorem mass_rows (x : I × J → 𝕜) :
    mass x = ∑ i, mass (fun j => x (i,j)) := by
  simp only [mass, Fintype.sum_prod_type]

theorem mass_cols (x : I × J → 𝕜) :
    mass x = ∑ j, mass (fun i => x (i,j)) := by
  rw [mass_rows]
  exact sum_comm

theorem Bound.kron {A : Matrix K I 𝕜} {B : Matrix L J 𝕜} {a b : ℝ}
    (hA : Bound a A) (hB : Bound b B) (ha : 0 ≤ a) : Bound (a*b) (A ⊗ₖ B) := by
  intro x
  let z := fun t : I × L => (B *ᵥ (fun j => x (t.1,j))) t.2
  have hz : mass z ≤ b * mass x := by
    rw [mass_rows z, mass_rows x, mul_sum]
    exact sum_le_sum fun i _ => hB (fun j => x (i,j))
  have he (l : L) : (fun k => ((A ⊗ₖ B) *ᵥ x) (k,l)) = A *ᵥ (fun i => z (i,l)) := by
    funext k
    simp only [z, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      mul_sum, mul_assoc]
  apply le_trans (b := a * mass z)
  · rw [mass_cols, mass_cols z, mul_sum]
    apply sum_le_sum
    intro l _
    rw [he]
    exact hA _
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz ha

theorem Bound.act {A : Matrix K I 𝕜} {a : ℝ} (h : Bound a A) (x : Matrix I Unit 𝕜) :
    ‖A * x‖^2 ≤ a * ‖x‖^2 := by
  simp only [rowSquare,Fintype.sum_unique]
  exact h (fun i => x i ())

variable [DecidableEq K]
def Orth (P : Matrix K K 𝕜) := Pᴴ=P ∧ P*P=P

theorem clip_map (X : Matrix K I 𝕜) (h : ‖X‖^2 ≤ Fintype.card K)
    {a : ℝ} (ha : 0 < a) :
    ∃ P : Matrix K K 𝕜, Orth P ∧ RCLike.re (1-P).trace ≤ Fintype.card K / a ∧
      Bound a (P * X) := by
  have he : RCLike.re (X*Xᴴ).trace ≤ a*(Fintype.card K/a) := by
    rw [rect_trace,RCLike.ofReal_re,mul_div_cancel₀ _ ha.ne']
    exact h
  obtain ⟨P,hp,hi,ht,hb⟩ := cutoff (posSemidef_self_mul_conjTranspose X)
    a _ ha.le (by positivity) he
  refine ⟨P,⟨hp,hi⟩,ht,?_⟩
  have hc : Cap a (P * X) := by
    unfold Cap
    rw [conjTranspose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc P X]
    exact hb
  intro x
  have hm := leftAction ha.le hc (of (fun i (_ : Unit) => x i))
  simp only [rowSquare,Fintype.sum_unique] at hm
  exact hm

#print axioms clip_map

end
end GrowthVolume
