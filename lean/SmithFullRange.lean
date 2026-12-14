import SmithIntrinsic

/-! Taking the infimum over all full-cut presentations of a tensor on a fixed
incidence map. No bond dimensions or tables enter the definition of the set. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra

/-- All full-cut presentations, evaluated in their own coordinates. -/
def fullValues (F : (∀ x, Q x) → K) : Set ℝ :=
  {z | ∃ (s : E → ℕ) (S : Tables K owner s Q) (N : Bonds K s),
    evaluate owner s S N = F ∧ FullCuts owner s S N ∧ cost v owner s p S N 1 = z}

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem widths_pos (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) : ∀ f, 0 < r f := by
  intro f
  apply Nat.pos_of_ne_zero
  intro h
  apply (nonzero_data owner r T M a ha).2 f
  ext i
  exact False.elim (Nat.not_lt_zero i.val (h ▸ i.isLt))

theorem FullCuts.full_range (h : FullCuts owner r T M)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    fullValues v owner p (evaluate owner r T M) = Set.range (cost v owner r p T M) := by
  ext z
  constructor
  · rintro ⟨s,S,N,he,k,rfl⟩
    have hs := widths_pos owner s S N a (by rw [he]; exact ha)
    rw [(FullCuts.intrinsic v owner r p T M S N h k
      (widths_pos owner r T M a ha) hs he.symm a ha).2.1]
    exact ⟨1,rfl⟩
  · rintro ⟨G,rfl⟩
    have he : evaluate owner r (move owner r T G) (moveBonds r M G) =
        evaluate owner r T M := funext (evaluate_gauge owner r T M G)
    refine ⟨r,move owner r T G,moveBonds r M G,he,?_,?_⟩
    · unfold FullCuts
      rw [he]
      exact h
    · rw [cost_mul,one_mul]

/-- In the ultrapower field used for attainment, the ground infimum is a
minimum among all full-cut presentations there. -/
theorem FullCuts.full_minimum (h : FullCuts owner r T M) (hp : ∀ f, 0 < p f)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    IsLeast (fullValues (norm v) owner p (fun x => emb v (evaluate owner r T M x)))
      (sInf (fullValues v owner p (evaluate owner r T M))) := by
  let S := mapTables (emb v) owner r T
  let N := mapBonds (emb v) r M
  have he : evaluate owner r S N = fun x => emb v (evaluate owner r T M x) :=
    funext (map_evaluate owner r T M (emb v))
  have hs : evaluate owner r S N a ≠ 0 := by
    rw [he]
    exact map_ne_zero_iff _ (emb v).injective |>.mpr ha
  rw [← he,FullCuts.full_range (norm v) owner r p S N (FullCuts.map owner r T M h (emb v)) a hs,
    FullCuts.full_range v owner r p T M h a ha]
  exact FullCuts.attain v owner r p T M h hp (widths_pos owner r T M a ha) a ha

end
end SmithGauge
