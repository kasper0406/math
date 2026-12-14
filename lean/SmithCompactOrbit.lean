import SmithControl
import SmithUltraCompact

/-! Infima of fixed network costs with injective single-end insertions are
attained in the valued ultralimit extension. The gauges need not be bounded
before scalar normalization. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra

theorem normalize_gauge {m : ℕ} (H : Gauge K m) (D : ℝ≥0)
    (hd : ∀ x y i j, v (H.inv x i) * v (H.val j y) ≤ D) :
    ∃ c : Kˣ, (∀ i j, v ((rescale c H).val i j) ≤ 1) ∧
      (∀ i j, v ((rescale c H).inv i j) ≤ D) := by
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨⟨a,b⟩,_,he⟩ := exists_max_image univ
      (fun z : Fin m × Fin m => v (H.val z.1 z.2)) (by
        obtain ⟨i⟩ := hm
        exact ⟨(i,i),mem_univ _⟩)
    have hmax (i j : Fin m) : v (H.val i j) ≤ v (H.val a b) := he (i,j) (mem_univ _)
    have hb : H.val a b ≠ 0 := by
      intro hz
      have hh : H.val = 0 := by
        ext i j
        exact v.zero_iff.mp (le_zero_iff.mp (by simpa [hz] using hmax i j))
      have ht := H.val_inv
      rw [hh,Matrix.zero_mul] at ht
      exact zero_ne_one ht
    let u : Kˣ := Units.mk0 _ hb
    refine ⟨u⁻¹,fun i j => ?_,fun i j => ?_⟩
    · rw [rescale_val,Units.val_inv_eq_inv_val,map_mul,map_inv₀,
        inv_mul_le_iff₀ (v.pos_iff.mpr u.ne_zero),mul_one]
      exact hmax i j
    · rw [rescale_inv,inv_inv,map_mul,mul_comm]
      exact hd i b j a
  · exact ⟨1,fun i => (hm ⟨i⟩).elim,fun i => (hm ⟨i⟩).elim⟩

theorem Detects.bounded (hd : Detects owner r T M) (hp : ∀ e, 0 < p e)
    (R : ℝ) (G : ℕ → Moves K r) (hg : ∀ n, cost v owner r p T M (G n) ≤ R) :
    ∃ c : ℕ → Half E → Kˣ, ∀ h, BoundedGauge v (fun n => scaled (c n) (G n) h) := by
  choose D hD using Detects.control v owner r p T M hd hp
  let b (h : Half E) := Real.toNNReal (Real.exp R) * D h
  have ha (n : ℕ) (h : Half E) (x y i j : Fin (r h.1)) :
      v ((G n h).inv x i) * v ((G n h).val j y) ≤ b h :=
    (hD h (G n) x y i j).trans (mul_le_mul_left (Real.toNNReal_mono (Real.exp_le_exp.mpr (hg n))) _)
  choose c hc hc' using fun n h => normalize_gauge v (G n h) (b h) (ha n h)
  exact ⟨c,fun h => ⟨fun i j => ⟨1,fun n => hc n h i j⟩,
    fun i j => ⟨b h,fun n => hc' n h i j⟩⟩⟩

theorem Detects.attain (hd : Detects owner r T M) (hp : ∀ e, 0 < p e)
    (ht : ∀ x, ∃ i, T x i ≠ 0) (hm : ∀ e, M e ≠ 0)
    (hb : BddBelow (Set.range (cost v owner r p T M))) :
    IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M) :=
  attain_scaled v owner r p T M hp ht hm hb (Detects.bounded v owner r p T M hd hp)

end
end SmithGauge
