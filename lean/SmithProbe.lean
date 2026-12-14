import SmithUltraOrbit
import SmithOrbit
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Insert a matrix at one bond end. Under a gauge move its coordinates
transform by conjugation. Injectivity is a rank test on the original data. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)


def insertAt {m : ℕ} (b : Bool) (R Z : Matrix (Fin m) (Fin m) K) :=
  if b then R * Z else Zᵀ * R

def edit (h : Half E) (Z : Matrix (Fin (r h.1)) (Fin (r h.1)) K) : Bonds K r :=
  Function.update M h.1 (insertAt h.2 (M h.1) Z)

omit [Fintype E] in
theorem edit_eq (h : Half E) (Z : Matrix (Fin (r h.1)) (Fin (r h.1)) K) :
    edit r M h Z h.1 = insertAt h.2 (M h.1) Z := Function.update_self _ _ _

omit [Fintype E] in
theorem edit_ne (h : Half E) (Z : Matrix (Fin (r h.1)) (Fin (r h.1)) K)
    (e : E) (he : e ≠ h.1) : edit r M h Z e = M e := Function.update_of_ne he _ _

theorem edit_prod (h : Half E) (Z : Matrix (Fin (r h.1)) (Fin (r h.1)) K) (σ : Label r) :
    (∏ e, edit r M h Z e (σ (e,false)) (σ (e,true))) =
      insertAt h.2 (M h.1) Z (σ (h.1,false)) (σ (h.1,true)) *
      ∏ e ∈ univ.erase h.1, M e (σ (e,false)) (σ (e,true)) := by
  rw [← mul_prod_erase _ _ (mem_univ h.1),edit_eq]
  congr 1
  refine prod_congr rfl fun e he => ?_
  rw [edit_ne r M h Z e (mem_erase.mp he).1]

def probe (h : Half E) :
    Matrix (Fin (r h.1)) (Fin (r h.1)) K →ₗ[K] ((∀ x, Q x) → K) where
  toFun Z := evaluate owner r T (edit r M h Z)
  map_add' Z W := by
    funext a
    unfold evaluate
    simp only [edit_prod,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    cases h.2 <;> simp [insertAt,add_mul,mul_add]
  map_smul' c Z := by
    funext a
    unfold evaluate
    simp only [edit_prod,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    cases h.2 <;> simp [insertAt] <;> ring

def Detects := ∀ h : Half E, Function.Injective (probe owner r T M h)

omit [∀ x, Fintype (Q x)] in
theorem probe_move (G : Moves K r) (h : Half E)
    (Z : Matrix (Fin (r h.1)) (Fin (r h.1)) K) :
    probe owner r (move owner r T G) (moveBonds r M G) h Z =
      probe owner r T M h ((G h).inv * Z * (G h).val) := by
  funext a
  change evaluate owner r _ _ _ = evaluate owner r _ _ _
  rw [← evaluate_gauge owner r T (edit r M h _) G a]
  congr 1
  funext e
  by_cases he : e = h.1
  · subst e
    rw [edit_eq,edit_eq]
    obtain ⟨e,b⟩ := h
    cases b
    · simp only [moveBonds,pair,insertAt,Bool.false_eq_true,ite_false,transpose_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G (e,false)).invᵀ (G (e,false)).valᵀ,← transpose_mul,
        (G (e,false)).val_inv,transpose_one,Matrix.one_mul]
    · simp [moveBonds,pair,insertAt,Matrix.mul_assoc]
  · rw [edit_ne _ _ _ _ e he,edit_ne _ _ _ _ e he]
    rfl

theorem probe_bound (hp : ∀ e, 0 < p e) (h : Half E)
    (i j : Fin (r h.1)) (a : ∀ x, Q x) :
    (v (probe owner r T M h (single i j 1) a) : ℝ) ≤
      Real.exp ((∑ x, vertex v (T x)) + ∑ e, logCost v (p e) (M e)) := by
  have he (e : E) (u w : Fin (r e)) :
      (v (edit r M h (single i j 1) e u w) : ℝ) ≤ Real.exp (logCost v (p e) (M e)) := by
    by_cases hz : e = h.1
    · subst e
      rw [edit_eq,insertAt]
      split
      · by_cases hw : w = j
        · subst w
          rw [mul_single_apply_same,mul_one]
          exact bond_entry v _ (hp _) _ _ _
        · rw [mul_single_apply_of_ne _ _ _ _ _ hw,map_zero,NNReal.coe_zero]
          exact (Real.exp_pos _).le
      · rw [transpose_single]
        by_cases hu : u = j
        · subst u
          rw [single_mul_apply_same,one_mul]
          exact bond_entry v _ (hp _) _ _ _
        · rw [single_mul_apply_of_ne _ _ _ _ _ hu,map_zero,NNReal.coe_zero]
          exact (Real.exp_pos _).le
    · rw [edit_ne _ _ _ _ _ hz]
      exact bond_entry v _ (hp _) _ _ _
  change (v (evaluate owner r T (edit r M h (single i j 1)) a) : ℝ) ≤ _
  unfold evaluate
  apply sum_bound v _ _ (Real.exp_pos _).le
  intro σ
  rw [map_mul,map_prod,map_prod, NNReal.coe_mul,NNReal.coe_prod,NNReal.coe_prod,
    Real.exp_add,Real.exp_sum,Real.exp_sum]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => NNReal.coe_nonneg _)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact Finset.prod_le_prod₀ (fun x _ => NNReal.coe_nonneg _) fun x _ => vertex_entry v _ _
  · exact Finset.prod_le_prod₀ (fun e _ => NNReal.coe_nonneg _) fun e _ => he e _ _

end
end SmithGauge
