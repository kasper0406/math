import SmithCoordinates

/-! Agreement for all simultaneous bond insertions follows from agreement
at one point and the one-bond pivot panels. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {e : E} {side : V → Bool} {m : ℕ}

variable (S : Tables K owner r Q) (N : Bonds K r)


omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem onSide_move (G : Moves K r) (d : V → Bool) (f : E) (b : Bool) (W : Bonds K r) :
    moveBonds r (onSide owner r M d f b W) G =
      onSide owner r (moveBonds r M G) d f b (moveBonds r W G) := by
  funext j
  unfold moveBonds onSide
  split_ifs <;> rfl

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem Aligned.all {G : Moves K r} (h : Aligned owner r T M S N G)
    (hr : ∀ f, 0 < r f) (hn : moveBonds r M G = N)
    (he : evaluate owner r T M = evaluate owner r S N) (W : Bonds K r) :
    evaluate owner r T W = evaluate owner r S (moveBonds r W G) := by
  suffices hi : ∀ J : Finset E, ∀ P : Bonds K r, (∀ f, f ∉ J → P f = M f) →
      evaluate owner r T P = evaluate owner r S (moveBonds r P G) from
    hi univ W (fun f hf => False.elim (hf (mem_univ f)))
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro P hp
    have hu : P = M := funext fun f => hp f (notMem_empty _)
    rw [hu,hn,he]
  | @insert f J _hf ih =>
    intro P hp
    obtain ⟨d,hc,a,b,hd,hm⟩ := h f
    have hd' : panel owner r T M d a b = panel owner r S N d a b := by
      unfold panel
      rw [he]
    have hout (l : Bool) (u z : Fin (r f) → ∀ x, Q x) :
        panel owner r T (onSide owner r M d f l P) d u z =
        panel owner r S (onSide owner r N d f l (moveBonds r P G)) d u z := by
      have ho : ∀ j, j ∉ J → onSide owner r M d f l P j = M j := by
        intro j hj
        unfold onSide
        split
        · next h' => exact hp j (by simp [h'.1,hj])
        · rfl
      have heq := ih _ ho
      rw [onSide_move,hn] at heq
      unfold panel
      rw [heq]
    have hall (u z : Fin (r f) → ∀ x, Q x) :
        panel owner r T P d u z = panel owner r S (moveBonds r P G) d u z := by
      rw [panel_reconstruct owner r T M hc hr a b hd,
          panel_reconstruct owner r S N hc hr a b (hd' ▸ hd),
          hout,hout,hd',hm]
      rfl
    funext x
    let i : Fin (r f) := ⟨0,hr f⟩
    have hxx : splice d x x = x := by funext j; simp [splice]
    simpa only [panel,of_apply,hxx] using
      congrArg (fun Z => Z i i) (hall (fun _ => x) (fun _ => x))

omit [Fintype E] [DecidableEq E] in
theorem moveBonds_cancel (G : Moves K r) :
    moveBonds r (moveBonds r M G⁻¹) G = M := by
  funext j
  simp only [moveBonds,Pi.inv_apply,← pair_mul,mul_inv_cancel]
  change ((1 : Matrix (Fin (r j)) (Fin (r j)) K)ᵀ * M j * 1) = M j
  simp

omit [∀ x, Fintype (Q x)] in
/-- After aligning the half-edge coordinates, all bond responses agree. -/
theorem FullCuts.responses (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f)
    (he : evaluate owner r T M = evaluate owner r S N) :
    ∃ G : Moves K r, moveBonds r M G = N ∧
      ∀ P, evaluate owner r (move owner r T G) P = evaluate owner r S P := by
  obtain ⟨G,hn,ha⟩ := FullCuts.align owner r T M S N h hr he
  refine ⟨G,hn,fun P => ?_⟩
  have hw := Aligned.all owner r T M S N ha hr hn he (moveBonds r P G⁻¹)
  have hz : evaluate owner r (move owner r T G) (moveBonds r (moveBonds r P G⁻¹) G) =
      evaluate owner r T (moveBonds r P G⁻¹) := funext (evaluate_gauge owner r T _ G)
  rw [moveBonds_cancel] at hw hz
  exact hz.trans hw

end
end SmithGauge
