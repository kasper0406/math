import SmithRootGap

/-! Physical contraction inequalities are preserved by any
additional grouped tensor. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q P : V → Type} [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)]
    (U : ∀ x, Matrix (P x) (Q x) K) (F : (∀ x,Q x) → K)

open scoped Kronecker
variable {R : V → Type} [∀ x, Fintype (R x)] (H : (∀ x,R x) → K)

omit [∀ x, Fintype (P x)] in
theorem physical_product_map (Y : ∀ x, Matrix (R x) (R x) K) :
    physicalMap (fun x => U x ⊗ₖ Y x) (physicalProduct F H) =
      physicalProduct (physicalMap U F) (physicalMap Y H) := by
  let e : (∀ x,Q x × R x) ≃ (∀ x,Q x) × (∀ x,R x) :=
    ⟨fun i => (fun x => (i x).1,fun x => (i x).2),fun j x => (j.1 x,j.2 x),
      fun _ => rfl,fun _ => rfl⟩
  funext i
  simp only [physicalProduct,physicalMap,sum_mul_sum]
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [e,Equiv.coe_fn_symm_mk,kroneckerMap_apply,prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

omit [∀ x, Fintype (P x)] in
theorem physical_id [∀ x, DecidableEq (Q x)] : physicalMap (fun _ => 1) F = F := by
  funext i
  rw [physicalMap,sum_eq_single i]
  · simp
  · intro j _ hj
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hj
    rw [prod_eq_zero (mem_univ x) (by exact one_apply_ne hx.symm),zero_mul]
  simp

theorem TreeIncidence.ancilla_le (h : TreeIncidence owner)
    (hu : ∀ x i j, v (U x i j) ≤ 1) (w : E → ℝ) (l : ℝ)
    (hw : ∀ i, 0 < w i) (hl : 0 < l) :
    treePrice v owner (physicalProduct (physicalMap U F) H) w l ≤
      treePrice v owner (physicalProduct F H) w l := by
  classical
  have he : physicalMap (fun x => U x ⊗ₖ (1 : Matrix (R x) (R x) K)) (physicalProduct F H) =
      physicalProduct (physicalMap U F) H := by rw [physical_product_map,physical_id]
  rw [← he]
  refine h.physical_price v owner _ _ ?_ w l hw hl
  intro x i j
  by_cases hh : i.2 = j.2
  · simp [Matrix.one_apply,hh,hu]
  simp [hh]

theorem TreeIncidence.ancilla_iso (h : TreeIncidence owner)
    (W : ∀ x, Matrix (Q x) (P x) K) [∀ x, DecidableEq (Q x)]
    (hinv : ∀ x, W x * U x = 1)
    (hu : ∀ x i j, v (U x i j) ≤ 1) (hw' : ∀ x i j, v (W x i j) ≤ 1)
    (w : E → ℝ) (l : ℝ) (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct (physicalMap U F) H) w l =
      treePrice v owner (physicalProduct F H) w l := by
  refine le_antisymm (h.ancilla_le v owner U F H hu w l hw hl) ?_
  simpa only [physical_inverse U F W hinv] using
    h.ancilla_le v owner W (physicalMap U F) H hw' w l hw hl

theorem TreeIncidence.assoc_price (h : TreeIncidence owner) (G : (∀ x,P x) → K)
    (w : E → ℝ) (l : ℝ) (hw : ∀ i, 0 < w i) (hl : 0 < l) :
    treePrice v owner (physicalProduct (physicalProduct F G) H) w l =
      treePrice v owner (physicalProduct F (physicalProduct G H)) w l := by
  refine Eq.trans ?_ (h.relabel v owner (physicalProduct F (physicalProduct G H))
    (fun x => Equiv.prodAssoc (Q x) (P x) (R x)) w l hw hl)
  exact congrArg (fun G => treePrice v owner G w l) (funext fun _ => mul_assoc _ _ _)

#print axioms TreeIncidence.ancilla_iso
#print axioms TreeIncidence.assoc_price
end
end SmithGauge
