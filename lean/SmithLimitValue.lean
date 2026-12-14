import SmithLimitBound

/-! The zero-parameter limit at every densely valued embedding.
The error estimate holds uniformly over the entire positive weight cone. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    {K : Type} [Field K] [IsAlgClosed K] (ψ : K →+* L)
    (F : (∀ x,Q x) → K)

omit [IsAlgClosed K] in
theorem maximum (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ∃ j, F j ≠ 0 ∧ ∀ x, v (ψ (F x)) ≤ v (ψ (F j)) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => v (ψ (F j))) ⟨i,mem_univ i⟩
  have hh : ψ (F i) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hi
  exact ⟨j,(map_ne_zero_iff ψ ψ.injective).mp (v.pos_iff.mp
    ((v.pos_iff.mpr hh).trans_le (hj i (mem_univ _)))),fun x => hj x (mem_univ _)⟩

theorem uniform_error (h : TreeIncidence owner) (hv : DenseLengths v)
    (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
      |rate v owner w (fun x => ψ (F x)) l - supportInf owner w F| ≤ l*C := by
  obtain ⟨j,hj,hm⟩ := maximum v ψ F i hi
  obtain ⟨B,hB,hc⟩ := bounds v owner ψ F h hv j hj hm
  let c := Real.log (v (ψ (F j)))
  refine ⟨max B c,le_max_of_le_left hB,?_⟩
  intro w hw l hl
  obtain ⟨ha,hb⟩ := hc w hw l hl
  have h1 := mul_le_mul_of_nonneg_left (le_max_left B c) hl.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right B c) hl.le
  change _ ≤ supportInf owner w F + l*c at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem varying (h : TreeIncidence owner) (hv : DenseLengths v)
    (i : ∀ x,Q x) (hi : F i ≠ 0)
    {J : Type} {f : Filter J} (w : J → E → ℝ) (hw : ∀ᶠ j in f, ∀ e, 0 < w j e)
    (l : J → ℝ) (hl : Tendsto l f (𝓝[>] 0)) :
    Tendsto (fun j => rate v owner (w j) (fun x => ψ (F x)) (l j) - supportInf owner (w j) F)
      f (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := uniform_error v owner ψ F h hv i hi
  have hu : Tendsto (fun j => l j*C) f (𝓝 0) := by
    simpa using (hl.mono_right nhdsWithin_le_nhds).mul_const C
  have ht := hl.eventually self_mem_nhdsWithin
  have ha := (hw.and ht).mono (fun j hj => abs_le.mp (hc (w j) hj.1 _ hj.2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hu.neg) hu (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)

theorem value (h : TreeIncidence owner) (hv : DenseLengths v)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (w : E → ℝ) (hw : ∀ e, 0 < w e) :
    Tendsto (rate v owner w (fun x => ψ (F x))) (𝓝[>] 0) (𝓝 (supportInf owner w F)) := by
  have hu := varying v owner ψ F h hv i hi (fun _ : ℝ => w)
    (Eventually.of_forall fun _ => hw) id (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0) from tendsto_id)
  simpa using hu.add_const (supportInf owner w F)

#print axioms uniform_error
#print axioms varying
#print axioms value

end
end SmithGauge.Limit
