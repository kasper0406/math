import SmithCompressTables

/-! Compression of arbitrary (even singular or redundant) presentations.
The input to the infimum comparison is only a separating cut at each edge. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

def HasCuts : Prop := ∀ e, ∃ d : V → Bool, Separates owner e d

theorem compress (D : E → V → Bool) (hc : ∀ e, Separates owner e (D e))
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0) :
    let s := cutSizes (evaluate owner r T M) D
    ∃ (S : Tables K owner s Q) (N : Bonds K s),
      evaluate owner s S N = evaluate owner r T M ∧ FullCuts owner s S N ∧
      (∀ x, vertex v (S x) ≤ vertex v (T x)) ∧
      (∀ e a, 0 < a → power v a (N e) ≤ power v a (M e)) ∧
      ∀ p : E → ℝ, (∀ e, 0 < p e) → cost v owner s p S N 1 ≤ cost v owner r p T M 1 := by
  intro s
  obtain ⟨B,hb,h⟩ := reduce_bonds v owner r T M D hc (widths_pos owner r T M i hi)
  unfold Reduced at h
  choose L Z R hl hr he hp using h
  let U : Inserts K r s := fun f => if f.2 then (R f.1)ᵀ else L f.1
  have hu : ∀ f i j, v (U f i j) ≤ 1 := by
    rintro ⟨e,b⟩ i j
    cases b
    · exact hl _ _ _
    · exact hr _ _ _
  have ho : outerBonds r s U Z = B := by
    funext e
    change L e * Z e * (R e)ᵀᵀ = B e
    rw [Matrix.transpose_transpose,he e]
  have hv := evaluate_squeeze owner r T s U Z
  rw [ho,hb] at hv
  have hi' : evaluate owner s (squeeze owner r T s U) Z i ≠ 0 := by rw [hv]; exact hi
  have ht := (nonzero_data owner s _ _ i hi').1
  refine ⟨_,Z,hv,full_of_sizes v owner s _ Z D hc (fun e => ?_),
    (fun x => squeeze_le v owner r T s U hu x (ht x)),hp,
    fun p hpos => squeeze_cost v owner r p T M s U Z hu hp i hi' hpos⟩
  rw [hv]

/-- All widths, all vertex coefficients and all bond matrices. -/
def allValues (F : (∀ x, Q x) → K) : Set ℝ :=
  {z | ∃ (s : E → ℕ) (S : Tables K owner s Q) (N : Bonds K s),
    evaluate owner s S N = F ∧ cost v owner s p S N 1 = z}

variable (F : (∀ x, Q x) → K)

omit [∀ x, Fintype (Q x)] in
theorem full_subset : fullValues v owner p F ⊆ allValues v owner p F := by
  rintro z ⟨s,S,N,h,_,he⟩
  exact ⟨s,S,N,h,he⟩

theorem coinitial_full (hc : HasCuts owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) :
    ∀ z ∈ allValues v owner p F, ∃ y ∈ fullValues v owner p F, y ≤ z := by
  choose D hd using hc
  rintro z ⟨s,S,N,rfl,rfl⟩
  obtain ⟨U,B,he,hf,-,-,hle⟩ := compress v owner s S N D hd i hi
  exact ⟨_,⟨_,U,B,he,hf,rfl⟩,hle p hp⟩

theorem all_eq_full (hc : HasCuts owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) :
    sInf (allValues v owner p F) = sInf (fullValues v owner p F) :=
  csInf_eq_csInf_of_forall_exists_le (coinitial_full v owner p F hc hp i hi)
    (fun z hz => ⟨z,full_subset v owner p F hz,le_rfl⟩)

theorem FullCuts.all_inf (h : FullCuts owner r T M) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0) :
    sInf (allValues v owner p (evaluate owner r T M)) = orbitInf v owner r p T M := by
  have hc : HasCuts owner := by
    intro e
    obtain ⟨d,hd,_⟩ := h e
    exact ⟨d,hd⟩
  rw [all_eq_full v owner p _ hc hp i hi,FullCuts.full_range v owner r p T M h i hi]
  rfl

open Ultra

theorem FullCuts.all_minimum (h : FullCuts owner r T M) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0) :
    IsLeast (allValues (norm v) owner p (fun x => emb v (evaluate owner r T M x)))
      (sInf (allValues v owner p (evaluate owner r T M))) := by
  have hc : HasCuts owner := by
    intro e
    obtain ⟨d,hd,_⟩ := h e
    exact ⟨d,hd⟩
  have hu := FullCuts.full_minimum v owner r p T M h hp i hi
  rw [all_eq_full v owner p _ hc hp i hi]
  refine ⟨full_subset _ _ _ _ hu.1,fun z hz => ?_⟩
  obtain ⟨y,hy,hz'⟩ := coinitial_full (norm v) owner p
    (fun x => emb v (evaluate owner r T M x)) hc hp i
    ((map_ne_zero_iff _ (emb v).injective).mpr hi) z hz
  exact (hu.2 hy).trans hz'

end
end SmithGauge
