import SmithFullStages

/-! Reconstruction through an arbitrary full-size pivot minor.
All bond matrices may vary simultaneously, including singular replacements. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {e : E} {side : V → Bool} {m : ℕ}


def onSide (side : V → Bool) (e : E) (d : Bool) (W : Bonds K r) : Bonds K r :=
  fun f => if f ≠ e ∧ side (owner (f,false)) = d then W f else M f

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem FullCuts.le (h : FullCuts owner r T M) {s : E → ℕ}
    (S : Tables K owner s Q) (N : Bonds K s) (hs : ∀ f, 0 < s f)
    (he : evaluate owner r T M = evaluate owner s S N) : r ≤ s := by
  intro f
  obtain ⟨side,hc,a,b,hd⟩ := h f
  rw [he] at hd
  change (panel owner s S N side a b).det ≠ 0 at hd
  obtain ⟨L,R,hp,-,-⟩ := panel_factor owner s S hc hs (r f)
  rw [hp] at hd
  have hy : (L N a * N f * R N b).rank ≤ Fintype.card (Fin (s f)) :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_le_card_width _))
  simpa only [rank_of_det_ne_zero hd,Fintype.card_fin] using hy

private theorem sew {n : ℕ} (L R X Y U Z D : Matrix (Fin n) (Fin n) K)
    (h : D = L * U * R) (hd : D.det ≠ 0) :
    X * Z * Y = X * U * R * D⁻¹ * (L * Z * R) * D⁻¹ * (L * U * Y) := by
  have h₁ : U * R * D⁻¹ * L = 1 := by
    apply mul_eq_one_comm.mp
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← h,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  have h₂ : R * D⁻¹ * L * U = 1 := by
    rw [Matrix.mul_assoc R D⁻¹,Matrix.mul_assoc]
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc L,← h,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  calc
    _ = X * (U * R * D⁻¹ * L) * Z * (R * D⁻¹ * L * U) * Y := by rw [h₁,h₂]; simp
    _ = _ := by simp only [Matrix.mul_assoc]

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
/-- Each of the two outer samples restores the central bond, so this identity
can be iterated by decreasing the number of changed bonds. -/
theorem panel_reconstruct (hc : Separates owner e side) (hr : ∀ f, 0 < r f)
    (a b : Fin (r e) → ∀ x, Q x) (hd : (panel owner r T M side a b).det ≠ 0)
    (W : Bonds K r) (u z : Fin (r e) → ∀ x, Q x) :
    panel owner r T W side u z =
      panel owner r T (onSide owner r M side e true W) side u b *
      (panel owner r T M side a b)⁻¹ *
      panel owner r T (Function.update M e (W e)) side a b *
      (panel owner r T M side a b)⁻¹ *
      panel owner r T (onSide owner r M side e false W) side a z := by
  obtain ⟨L,R,hp,hl,hr'⟩ := panel_factor owner r T hc hr (r e)
  rw [hp W,hp (onSide _ _ _ _ _ true _),hp (onSide _ _ _ _ _ false _),
    hp (Function.update _ _ _), Function.update_self,
    hl (Function.update _ _ _) M (fun f hf _ => Function.update_of_ne hf _ _),
    hr' (Function.update _ _ _) M (fun f hf _ => Function.update_of_ne hf _ _),
    hl (onSide _ _ _ _ _ true _) W (fun f hf hs => by simp [onSide,hf,hs]),
    hr' (onSide _ _ _ _ _ true _) M (fun f _ hs => by simp [onSide,hs]),
    hl (onSide _ _ _ _ _ false _) M (fun f _ hs => by simp [onSide,hs]),
    hr' (onSide _ _ _ _ _ false _) W (fun f hf hs => by simp [onSide,hf,hs])]
  simpa only [onSide,ne_eq,not_true_eq_false, false_and, ite_false] using
    sew (L M a) (R M b) (L W u) (R W z) (M e) (W e) _ (hp M a b) hd

end
end SmithGauge
