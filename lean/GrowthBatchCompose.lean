import GrowthBatchProject

/-! Composition with independent copies at simultaneous rank and
Euclidean-growth prices. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α I J K A B C ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [DecidableEq α] [AddGroup α]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [Fintype ρ]

/-- Every equation, including those for three labels not all equal. -/
def Copies (w : ρ → Inner 𝕜 α I J K) (T : I → J → K → 𝕜) : Prop :=
  ∀ i j k x y z, value w ((),(),()) ((i,x),(j,y),(k,z)) =
    if i = j then (if i = k then T x y z else 0) else 0

omit [Fintype I] [Fintype J] [Fintype K] [Fintype α] [AddGroup α] in
theorem Copies.apply {w : ρ → Inner 𝕜 α I J K} {T : I → J → K → 𝕜}
    (hw : Copies w T) (x : I) (y : J) (z : K) (i j k : α) :
    ∑ t, (w t).x () (i,x) * ((w t).y () (j,y) * (w t).z () (k,z)) =
      if i = j then (if i = k then T x y z else 0) else 0 := by
  rw [← value_apply]
  exact hw i j k x y z

omit [Fintype I] [Fintype J] [Fintype K] [AddGroup α] in
theorem Copies.contract {w : ρ → Inner 𝕜 α I J K} {T : I → J → K → 𝕜}
    (hw : Copies w T) (x : I) (y : J) (z : K) (X Y Z : α → 𝕜) :
    (∑ t, (∑ i, X i * (w t).x () (i,x)) *
      ((∑ j, Y j * (w t).y () (j,y)) * (∑ k, Z k * (w t).z () (k,z)))) =
      T x y z * ∑ i, X i * (Y i * Z i) := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, ∑ k, (X i * (Y j * Z k)) *
        (if i = j then (if i = k then T x y z else 0) else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← hw.apply x y z,mul_sum]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by
      simp only [mul_ite,mul_zero,sum_ite_irrel,sum_ite_eq,mem_univ,ite_true,sum_const_zero]
      ring

omit [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C] in
theorem Copies.exact_join {w : ρ → Inner 𝕜 α I J K} {T : I → J → K → 𝕜}
    (hw : Copies w T) (u : α → Atom 𝕜 A B C) (a : Draw α)
    (x : I) (y : J) (z : K) (b : A) (c : B) (d : C) :
    value (fun t => joined (w t) u a) ((),(),()) ((x,b),(y,c),(z,d)) =
      T x y z * value u ((),(),()) (b,c,d) := by
  let X i := sgn 𝕜 a.2.1 i * (u (a.1+i)).x () b
  let Y i := sgn 𝕜 a.2.2 i * (u (a.1+i)).y () c
  let Z i := sgn 𝕜 (xorWith a.2.1 a.2.2) i * (u (a.1+i)).z () d
  have he (i) : X i * (Y i * Z i) =
      (u (a.1+i)).x () b * ((u (a.1+i)).y () c * (u (a.1+i)).z () d) := by
    unfold X Y Z
    rw [mul_mul_mul_comm (sgn 𝕜 a.2.2 i) _ (sgn 𝕜 (xorWith a.2.1 a.2.2) i),
      mul_mul_mul_comm (sgn 𝕜 a.2.1 i) _ (sgn 𝕜 a.2.2 i * _),triple,one_mul]
  have hs : ∑ i, X i * (Y i * Z i) = value u ((),(),()) (b,c,d) := by
    simp only [he,value_apply]
    exact Equiv.sum_comp (Equiv.addLeft a.1) (fun i => (u i).x () b * ((u i).y () c * (u i).z () d))
  rw [← hs,← hw.contract,value_apply]
  simp only [joined,signed,pieces,Matrix.of_apply,X,Y,Z]
  simp only [← mul_assoc]
  simp only [mul_right_comm (sgn 𝕜 _ _)]

/-- An M-product outer formula can be inserted into M independent
copies of any tensor. The new product count is that of the inner
algorithm, and its cost is at most the product of costs divided by M. -/
theorem compose (w : ρ → Inner 𝕜 α I J K) (T : I → J → K → 𝕜)
    (hw : Copies w T) (u : α → Atom 𝕜 A B C) :
    ∃ v : ρ → Atom 𝕜 (I × A) (J × B) (K × C),
      (∀ x y z b c d, value v ((),(),()) ((x,b),(y,c),(z,d)) =
        T x y z * value u ((),(),()) (b,c,d)) ∧
      (Fintype.card α : ℝ) * growth v ≤ growth w * growth u := by
  obtain ⟨u',s,ht,hu,hs,hg⟩ := balanced u
  obtain ⟨a,ha⟩ := pick w u' s hu hs
  rw [hg] at ha
  refine ⟨fun t => joined (w t) u' a,?_,ha⟩
  intro x y z b c d
  rw [← ht]
  exact hw.exact_join u' a x y z b c d
#print axioms compose
end
end GrowthBatch
