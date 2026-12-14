import SmithFullRange
import SmithTensorNetwork

/-! The full-cut product and the single-family detection hypothesis.
The latter remains an explicit premise over the algebraic closure of
the residue field of the minimizing extension. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra SmithMixed.Flag
open scoped Kronecker

variable (s : E → ℕ) {P : V → Type} [∀ x, Fintype (P x)]
    (S : Tables K owner s P) (N : Bonds K s)

/-- Two presentations together with common cuts. Their rows and columns
can be chosen independently at every cut. -/
def CommonCuts : Prop :=
  ∀ e, ∃ d : V → Bool, Separates owner e d ∧
    (∃ a b : Fin (r e) → ∀ x, Q x, (panel owner r T M d a b).det ≠ 0) ∧
    (∃ a b : Fin (s e) → ∀ x, P x, (panel owner s S N d a b).det ≠ 0)

omit [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)] [DecidableEq V] in
theorem CommonCuts.full (h : CommonCuts owner r T M s S N) :
    FullCuts owner r T M ∧ FullCuts owner s S N ∧
      FullCuts owner (r*s) (joinTables owner r s T S) (joinBonds r s M N) := by
  constructor
  · intro e
    obtain ⟨d,hc,h₁,_⟩ := h e
    exact ⟨d,hc,h₁⟩
  constructor
  · intro e
    obtain ⟨d,hc,_,h₂⟩ := h e
    exact ⟨d,hc,h₂⟩
  intro e
  obtain ⟨d,hc,⟨a,b,ha⟩,⟨u,z,hu⟩⟩ := h e
  let f : Fin ((r*s) e) ≃ Fin (r e) × Fin (s e) := finProdFinEquiv.symm
  let l := fun i x => (a (f i).1 x,u (f i).2 x)
  let c := fun j x => (b (f j).1 x,z (f j).2 x)
  refine ⟨d,hc,l,c,?_⟩
  let A := panel owner r T M d a b
  let B := panel owner s S N d u z
  have he : (Matrix.of fun i j => evaluate owner (r*s)
      (joinTables owner r s T S) (joinBonds r s M N) (splice d (l i) (c j))) =
      join A B := by
    ext i j
    have hs : splice d (l i) (c j) = fun x =>
        (splice d (a (f i).1) (b (f j).1) x,splice d (u (f i).2) (z (f j).2) x) := by
      funext x
      by_cases hx : d x = true <;> simp [splice,hx,l,c]
    rw [Matrix.of_apply,hs,evaluate_join]
    rfl
  rw [he]
  have h₁ : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  have h₂ : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hu)
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (joint h₁.unit h₂.unit).isUnit)

theorem CommonCuts.full_add_detection [PerfectField (Residue (norm v))]
    (h : CommonCuts owner r T M s S N) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0)
    (hv : DenseLengths v)
    (hdet : ∀ x, Joint.RationalDetection (AlgebraicClosure (Residue (norm v))) (Ends owner x)) :
    sInf (fullValues v owner p (evaluate owner (r*s)
      (joinTables owner r s T S) (joinBonds r s M N))) =
      sInf (fullValues v owner p (evaluate owner r T M)) +
      sInf (fullValues v owner p (evaluate owner s S N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := CommonCuts.full owner r T M s S N h
  have ht := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [FullCuts.full_range v owner (r*s) p _ _ h₃ _ ht,
    FullCuts.full_range v owner r p _ _ h₁ i hi, FullCuts.full_range v owner s p _ _ h₂ j hj]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy,he⟩ := FullCuts.add_iff v owner r p T M s S N h₁ h₂ hp
    (widths_pos owner r T M i hi) (widths_pos owner s S N j hj) i j hi hj hv
  exact he.mpr (detection_test (norm v) hx hy hdet)

variable {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation L ℝ≥0)

theorem FullCuts.stages_add_detection [PerfectField (Residue (norm w))]
    (h : FullCuts owner r T M) (k : FullCuts owner s S N)
    (hp : ∀ e, 0 < p e) (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0)
    (hw : DenseLengths w)
    (hdet : ∀ x, Joint.RationalDetection (AlgebraicClosure (Residue (norm w))) (Ends owner x)) :
    stages owner (r*s) p (joinTables owner r s T S) (joinBonds r s M N) w =
      stages owner r p T M w + stages owner s p S N w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy,he⟩ := FullCuts.stages_iff owner r p T M w s S N h k hp
    (widths_pos owner r T M i hi) (widths_pos owner s S N j hj) i j hi hj hw
  exact he.mpr (detection_test (norm w) hx hy hdet)

end
end SmithGauge
