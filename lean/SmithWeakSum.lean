import SmithWeakTree

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {S : Type} [Nonempty S] (v : S → Valuation K ℝ≥0)
    {B : S → Type} [∀ i, Field (B i)]
    (w : ∀ i, Valuation (B i) ℝ≥0) (φ : ∀ i, K →+* B i)
    (hφ : ∀ i x, w i (φ i x) = v i x) (hD : Approx w φ)

variable [Fintype S] (p : S → E → ℝ) (hp : ∀ i e, 0 < p i e)
    (F : (∀ x,Q x) → K) (hf : FullCuts owner r T M)
    (he : evaluate owner r T M = F) (a : ∀ x,Q x) (ha : F a ≠ 0)
local notation "f" => (fun i => treeInf (w i) owner (p i) (fun x => φ i (F x)))

omit [Fintype S] in
include hD hφ hp hf he ha in
theorem joint (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Moves K r, ∀ i,
      f i ≤ cost (v i) owner r (p i) T M H ∧ cost (v i) owner r (p i) T M H < f i + ε := by
  have hn := (congrFun he a).trans_ne ha
  have eq (i : S) : f i = orbitInf (v i) owner r (p i) T M := by
    dsimp only
    rw [FullCuts.all_map owner r _ T M F (w i) (φ i) hf (hp i) a ha he,
      orbitInf,orbitInf,ranges owner r T M v w φ hφ hD]
  have hx (i : S) : ∃ G : Moves (B i) r, cost (w i) owner r (p i)
      (mapTables (φ i) owner r T) (mapBonds (φ i) r M) G < f i + ε := by
    rw [eq,orbitInf,ranges owner r T M v w φ hφ hD]
    obtain ⟨_,⟨G,rfl⟩,hg⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (cost (w i) owner r (p i) (mapTables (φ i) owner r T) (mapBonds (φ i) r M))) (lt_add_of_pos_right _ hε)
    exact ⟨G,hg⟩
  choose G hG using hx
  obtain ⟨H,hH⟩ := realize owner r T M v w φ hφ hD G
  exact ⟨H,fun i => ⟨(eq i).le.trans (orbitInf_bounds (v i) owner r (p i) T M (hp i) a hn H).2,
    (hH i (p i)).trans_lt (hG i)⟩⟩

include hD hφ hp hf he ha in
theorem weighted (μ : S → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (⨅ H : Moves K r, ∑ i, μ i * cost (v i) owner r (p i) T M H) =
      ∑ i, μ i * f i := by
  let c := fun H : Moves K r => ∑ i, μ i * cost (v i) owner r (p i) T M H
  let y := ∑ i, μ i * f i
  have hl (H : Moves K r) : y ≤ c H := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    dsimp only
    rw [FullCuts.all_map owner r _ T M F (w i) (φ i) hf (hp i) a ha he,
      orbitInf,← ranges owner r T M v w φ hφ hD]
    exact (orbitInf_bounds (v i) owner r (p i) T M (hp i) a ((congrFun he a).trans_ne ha) H).2
  change iInf c = y
  refine le_antisymm ?_ (le_ciInf hl)
  have hc : BddBelow (Set.range c) := ⟨y,Set.forall_mem_range.mpr hl⟩
  by_contra! h
  let m := ∑ i, μ i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hμ i
  let ε := (iInf c - y) / (1+m)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨H,hH⟩ := joint owner r T M v w φ hφ hD p hp F hf he a ha ε hε
  have hu : iInf c ≤ ∑ i, μ i * (f i+ε) := (ciInf_le hc H).trans (sum_le_sum
    fun i _ => mul_le_mul_of_nonneg_left (hH i).2.le (hμ i))
  simp only [mul_add,sum_add_distrib,← sum_mul] at hu
  have ht : ε*(1+m) = iInf c - y := div_mul_cancel₀ _ (by positivity)
  change iInf c ≤ y + m*ε at hu
  linarith

#print axioms joint
#print axioms weighted

end
end SmithGauge.Weak
