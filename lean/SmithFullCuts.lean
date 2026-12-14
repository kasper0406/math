import SmithSeparate
import SmithCompactOrbit
import SmithUltraProduct

/-! Full bond-size minors at the separating cuts imply injectivity of every
single-end insertion. This supplies compactness without a gauge hypothesis. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra

/-- A witness consists only of a vertex partition and a nonvanishing
minor of the physical contraction of size equal to the bond dimension. -/
def FullCuts : Prop :=
  ∀ e, ∃ side : V → Bool, Separates owner e side ∧
    ∃ a b : Fin (r e) → ∀ x, Q x,
      (Matrix.of fun i j => evaluate owner r T M (splice side (a i) (b j))).det ≠ 0

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem FullCuts.invertible (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f) (e : E) :
    (M e).det ≠ 0 ∧ Function.Injective (fun Z => evaluate owner r T (Function.update M e Z)) := by
  obtain ⟨side,hs,a,b,hdet⟩ := h e
  obtain ⟨L,R,he⟩ := cut_factor owner r T M hs hr a b
  have hd := he (M e)
  rw [Function.update_eq_self] at hd
  rw [hd,det_mul,det_mul] at hdet
  have hl : IsUnit L.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  have hr' : IsUnit R.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)
  refine ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hdet),fun Z W hw => ?_⟩
  have eq : L*Z*R = L*W*R := by
    rw [← he,← he]
    ext i j
    exact congrFun hw _
  have h₁ := congrArg (fun U => U * R⁻¹) eq
  simp only [mul_nonsing_inv_cancel_right _ _ hr'] at h₁
  have h₂ := congrArg (fun U => L⁻¹ * U) h₁
  simpa only [nonsing_inv_mul_cancel_left _ _ hl] using h₂

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem FullCuts.detects (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f) :
    Detects owner r T M := by
  rintro ⟨e,b⟩ X Y he
  obtain ⟨hd,hf⟩ := FullCuts.invertible owner r T M h hr e
  have hm : IsUnit (M e).det := isUnit_iff_ne_zero.mpr hd
  have hz : insertAt b (M e) X = insertAt b (M e) Y := hf he
  cases b
  · simp only [insertAt,Bool.false_eq_true,ite_false] at hz
    have hu := congrArg (fun U => U * (M e)⁻¹) hz
    simp only [mul_nonsing_inv_cancel_right _ _ hm] at hu
    exact Matrix.transpose_injective hu
  · simp only [insertAt,ite_true] at hz
    have hu := congrArg (fun U => (M e)⁻¹ * U) hz
    simpa only [nonsing_inv_mul_cancel_left _ _ hm] using hu

theorem FullCuts.attain (h : FullCuts owner r T M) (hp : ∀ e, 0 < p e) (hr : ∀ e, 0 < r e)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0) :
    IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M) := by
  obtain ⟨ht,hm⟩ := nonzero_data owner r T M i hi
  exact Detects.attain v owner r p T M (FullCuts.detects owner r T M h hr)
    hp ht hm (cost_bddBelow v owner r p T M hp i hi)

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem FullCuts.distinct (h : FullCuts owner r T M) (e : E) :
    owner (e,false) ≠ owner (e,true) := by
  obtain ⟨side,hs,_⟩ := h e
  intro hx
  exact hs.right ((congrArg side hx.symm).trans hs.left)

theorem FullCuts.optimal (h : FullCuts owner r T M) (hp : ∀ e, 0 < p e) (hr : ∀ e, 0 < r e)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0) (hv : DenseLengths v) :
    ∃ G X d a,
      Prepared (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) G X d a ∧
      Certified (norm v) owner r p X d a ∧
      ∀ L, extended v owner r p T M G ≤ extended v owner r p T M L :=
  optimal_certified v owner r p T M hv (FullCuts.distinct owner r T M h)
    hp hr (fun e => (FullCuts.invertible owner r T M h hr e).1) i hi
      (FullCuts.attain v owner r p T M h hp hr i hi)

variable (s : E → ℕ) {P : V → Type} [∀ x, Fintype (P x)]
    (S : Tables K owner s P) (N : Bonds K s)

/-- For presentations with full cut witnesses, additivity of the original
two infima is equivalent to one family of mixed residue tests in the
extension. Neither input needs an attained minimum over K. -/
theorem FullCuts.add_iff (h : FullCuts owner r T M) (k : FullCuts owner s S N)
    (hp : ∀ e, 0 < p e) (hr : ∀ e, 0 < r e) (hs : ∀ e, 0 < s e)
    (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0) (hv : DenseLengths v) :
    ∃ G H X Y d f a b,
      Prepared (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) G X d a ∧
      Prepared (norm v) owner s p (mapTables (emb v) owner s S) (mapBonds (emb v) s N) H Y f b ∧
      Certified (norm v) owner r p X d a ∧ Certified (norm v) owner s p Y f b ∧
      (orbitInf v owner (r*s) p (joinTables owner r s T S) (joinBonds r s M N) =
        orbitInf v owner r p T M + orbitInf v owner s p S N ↔ ProductTest (norm v) X Y a b) :=
  Ultra.add_iff v owner r s p T S M N hv (FullCuts.distinct owner r T M h) hp hr hs
    (fun e => (FullCuts.invertible owner r T M h hr e).1)
    (fun e => (FullCuts.invertible owner s S N k hs e).1) i j hi hj
    (FullCuts.attain v owner r p T M h hp hr i hi)
    (FullCuts.attain v owner s p S N k hp hs j hj)

end
end SmithGauge
