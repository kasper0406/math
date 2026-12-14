import SmithCompress
import SmithFullProduct

/-! Shrink the rank of one bond at a time inside the original coordinate
spaces. The physical tensor is unchanged, so all physical cut ranks stay fixed. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

def samples (Q : V → Type) [∀ x, Fintype (Q x)] :=
  (Fintype.equivFin (∀ x, Q x)).symm

def unfolding (F : (∀ x, Q x) → K) (d : V → Bool) :=
  Matrix.of fun i j => F (splice d (samples Q i) (samples Q j))

def cutSizes (F : (∀ x, Q x) → K) (D : E → V → Bool) (e : E) :=
  (unfolding F (D e)).rank

include v in
theorem full_of_sizes (D : E → V → Bool) (hc : ∀ e, Separates owner e (D e))
    (hr : ∀ e, r e = cutSizes (evaluate owner r T M) D e) :
    FullCuts owner r T M := by
  intro e
  refine ⟨D e,hc e,?_⟩
  generalize hs : r e = n
  have hn := hs.symm.trans (hr e)
  rw [hn]
  obtain ⟨a,b,h⟩ := SmithIdeal.rank_panel v (unfolding (evaluate owner r T M) (D e))
  exact ⟨(samples Q) ∘ a,(samples Q) ∘ b,h⟩

omit [Field K] [Fintype E] [DecidableEq E] in
theorem unfolding_injective (d : V → Bool) :
    Function.Injective (fun F : (∀ x, Q x) → K => unfolding F d) := by
  intro F G h
  funext x
  obtain ⟨i,rfl⟩ := (samples Q).surjective x
  have hs : splice d (samples Q i) (samples Q i) = samples Q i := by
    funext y
    simp [splice]
  simpa only [unfolding,Matrix.of_apply,hs] using congrArg (fun U => U i i) h

/-- An old-width matrix with a contractive factorization through a new bond.
The power bound holds simultaneously for all positive edge exponents. -/
def Reduced (e : E) (d : ℕ) (X : Matrix (Fin (r e)) (Fin (r e)) K) : Prop :=
  ∃ (U : Matrix (Fin (r e)) (Fin d) K) (Z : Matrix (Fin d) (Fin d) K)
    (W : Matrix (Fin d) (Fin (r e)) K),
    (∀ i j, v (U i j) ≤ 1) ∧ (∀ i j, v (W i j) ≤ 1) ∧ X = U*Z*W ∧
    ∀ a : ℝ, 0 < a → power v a Z ≤ power v a (M e)

theorem reduce_at (hr : ∀ f, 0 < r f) (e : E) (d : V → Bool) (hc : Separates owner e d) :
    ∃ X, Reduced v r M e (unfolding (evaluate owner r T M) d).rank X ∧
      evaluate owner r T (Function.update M e X) = evaluate owner r T M := by
  let f := samples Q
  obtain ⟨L,R,hp,hl,hr'⟩ := panel_factor owner r T hc hr (Fintype.card (∀ x, Q x))
  have he (X : Matrix (Fin (r e)) (Fin (r e)) K) :
      unfolding (evaluate owner r T (Function.update M e X)) d = L M f * X * R M f := by
    change panel owner r T (Function.update M e X) d f f = _
    rw [hp,Function.update_self,
      hl (Function.update _ _ _) M (fun j hj _ => Function.update_of_ne hj _ _),
      hr' (Function.update _ _ _) M (fun j hj _ => Function.update_of_ne hj _ _)]
  have hm := he (M e)
  rw [Function.update_eq_self] at hm
  obtain ⟨U,Z,W,hu,hw,hz,hb⟩ := SmithIdeal.trim v (L M f) (M e) (R M f)
    (congrArg Matrix.rank hm.symm)
  refine ⟨U*Z*W,⟨U,Z,W,hu,hw,rfl,hb⟩,unfolding_injective d ?_⟩
  exact (he _).trans (hz.trans hm.symm)

/-- Completed edges are never touched again. The exterior factors for a
later edge are recomputed using the current, partially reduced bonds. -/
theorem reduce_bonds (D : E → V → Bool) (hc : ∀ e, Separates owner e (D e))
    (hr : ∀ f, 0 < r f) :
    ∃ B : Bonds K r, evaluate owner r T B = evaluate owner r T M ∧
      ∀ e, Reduced v r M e (cutSizes (evaluate owner r T M) D e) (B e) := by
  let s := cutSizes (evaluate owner r T M) D
  have h (J : Finset E) : ∃ B : Bonds K r, evaluate owner r T B = evaluate owner r T M ∧
      (∀ e ∈ J, Reduced v r M e (s e) (B e)) ∧ ∀ e ∉ J, B e = M e := by
    induction J using Finset.induction_on with
    | empty => exact ⟨M,rfl,by simp,fun _ _ => rfl⟩
    | @insert e J he ih =>
      obtain ⟨B,hb,hj,ho⟩ := ih
      obtain ⟨X,hx,hv⟩ := reduce_at v owner r T B hr e (D e) (hc e)
      rw [hb] at hx
      refine ⟨Function.update B e X,hv.trans hb,?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · rw [Function.update_self]
          unfold Reduced at hx
          rw [ho _ he] at hx
          exact hx
        · rw [Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf))]
          exact hj _ hf
      · intro f hf
        have h' := not_or.mp (mt mem_insert.mpr hf)
        rw [Function.update_of_ne h'.1,ho f h'.2]
  obtain ⟨B,hb,hj,-⟩ := h univ
  exact ⟨B,hb,fun e => hj e (mem_univ _)⟩

end
end SmithGauge
