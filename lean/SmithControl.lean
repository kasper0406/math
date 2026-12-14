import SmithProbe

/-! A bound on the cost forces a bound on every conjugation coefficient.
There is no discreteness, algebraic closure, or completeness assumption. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)


private theorem inverse_bound {I : Type} [Fintype I] {m : ℕ}
    (f : Matrix (Fin m) (Fin m) K →ₗ[K] (I → K)) (hf : Function.Injective f) :
    ∃ c : ℝ≥0, ∀ (Z : Matrix (Fin m) (Fin m) K) (B : ℝ≥0), (∀ a, v (f Z a) ≤ B) →
      ∀ i j, v (Z i j) ≤ B*c := by
  classical
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let d (a : I) := g (Pi.single a (1 : K))
  let s (x : I × Fin m × Fin m) := v (d x.1 x.2.1 x.2.2)
  obtain ⟨c,hc⟩ := (Set.finite_range s).bddAbove
  refine ⟨c,fun Z B hb i j => ?_⟩
  have he : f Z = ∑ a, f Z a • Pi.single a (1 : K) := by
    funext a
    rw [Finset.sum_apply,sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · simp
  have hz : Z = ∑ a, f Z a • d a := by
    have h := DFunLike.congr_fun hg Z
    change g (f Z) = Z at h
    conv_lhs => rw [← h,he,map_sum]
    simp only [map_smul,d]
  conv_lhs => rw [hz,Matrix.sum_apply]
  apply v.map_sum_le
  intro a _
  rw [Matrix.smul_apply,smul_eq_mul,map_mul]
  exact mul_le_mul' (hb a) (hc (Set.mem_range_self (a,i,j)))

private theorem sandwich {m : ℕ} (H : Gauge K m) (x y i j : Fin m) :
    (H.inv * (single i j 1 : Matrix (Fin m) (Fin m) K) * H.val) x y = H.inv x i * H.val j y := by
  rw [Matrix.mul_apply,sum_eq_single j]
  · rw [mul_single_apply_same,mul_one]
  · intro l _ hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  · simp

theorem Detects.control (hd : Detects owner r T M) (hp : ∀ e, 0 < p e) (h : Half E) :
    ∃ c : ℝ≥0, ∀ (G : Moves K r) (x y i j : Fin (r h.1)),
      v ((G h).inv x i) * v ((G h).val j y) ≤
        Real.toNNReal (Real.exp (cost v owner r p T M G)) * c := by
  obtain ⟨c,hc⟩ := inverse_bound v _ (hd h)
  refine ⟨c,fun G x y i j => ?_⟩
  rw [← map_mul,← sandwich]
  apply hc
  intro a
  rw [← probe_move owner r T M G h (single i j 1)]
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact probe_bound v owner r p (move owner r T G) (moveBonds r M G) hp h i j a

end
end SmithGauge
