import SmithRootPhysical

/-! Reindexing the physical factors is an isometry, in particular
for a swap of the two tensors in a grouped product. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q P : V → Type} [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)]
    (U : ∀ x, Matrix (P x) (Q x) K) (F : (∀ x,Q x) → K)

theorem TreeIncidence.relabel (h : TreeIncidence owner)
    (e : ∀ x, P x ≃ Q x)
    (w : E → ℝ) (l : ℝ) (hw : ∀ i, 0 < w i) (hl : 0 < l) :
    treePrice v owner (fun i : ∀ x,P x => F (fun x => e x (i x))) w l =
      treePrice v owner F w l := by
  classical
  let A := fun x => Matrix.of fun i j => if e x i = j then (1:K) else 0
  let B := fun x => Matrix.of fun i j => if (e x).symm i = j then (1:K) else 0
  have he : physicalMap A F = (fun i : ∀ x,P x => F (fun x => e x (i x))) := by
    funext i
    unfold physicalMap
    rw [sum_eq_single (fun x => e x (i x))]
    · simp [A]
    · intro j _ hj
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hj
      rw [prod_eq_zero (mem_univ x) (by simp [A,hx.symm]),zero_mul]
    simp
  rw [← he]
  refine h.physical_iso v owner A F B ?_ ?_ ?_ w l hw hl
  · intro x
    ext i j
    simp only [B,A,Matrix.of_apply,Matrix.mul_apply,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,Equiv.apply_symm_apply,Matrix.one_apply]
  · intro x i j
    simp only [A,Matrix.of_apply]
    split <;> simp
  intro x i j
  simp only [B,Matrix.of_apply]
  split <;> simp

theorem TreeIncidence.swap_price (h : TreeIncidence owner)
    (H : (∀ x,P x) → K)
    (w : E → ℝ) (l : ℝ) (hw : ∀ i, 0 < w i) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l = treePrice v owner (physicalProduct H F) w l := by
  refine Eq.trans ?_ (h.relabel v owner (physicalProduct H F)
    (fun x => Equiv.prodComm (Q x) (P x)) w l hw hl)
  exact congrArg (fun G => treePrice v owner G w l) (funext fun _ => mul_comm _ _)

#print axioms TreeIncidence.swap_price
end
end SmithGauge
