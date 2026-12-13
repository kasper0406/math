import SmithContraction

/-! A nonzero contracted coefficient bounds the full gauge orbit below.
The estimate also applies over finite and infinite valued extensions. -/
namespace SmithGauge
open Matrix SmithReductionSpectrum Finset
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- The nonarchimedean triangle inequality with a real upper bound. -/
theorem sum_bound {I : Type*} [Fintype I] (f : I → K) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, (v (f i) : ℝ) ≤ b) : (v (∑ i, f i) : ℝ) ≤ b := by
  let c : ℝ≥0 := ⟨b,hb⟩
  have he : v (∑ i, f i) ≤ c := v.map_sum_le fun i _ => NNReal.coe_le_coe.mp (h i)
  exact NNReal.coe_le_coe.mpr he

theorem vertex_entry {D P : Type*} [Fintype D] [Fintype P] {m : D → ℕ}
    (T : Slot P m → K) (x : Slot P m) :
    (v (T x) : ℝ) ≤ Real.exp (vertex v T) := by
  classical
  by_cases h : T x = 0
  · rw [h,map_zero,NNReal.coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun j => v (T j)) ⟨x,mem_univ _⟩
  have hp := (v.pos_iff.mpr h).trans_le (hy x (mem_univ _))
  rw [vertex_of_max v T y hp (fun j => hy j (mem_univ _)),Real.exp_log (NNReal.coe_pos.mpr hp)]
  exact NNReal.coe_le_coe.mpr (hy x (mem_univ _))

/-- Each bond coefficient is bounded by the unnormalized Smith power norm. In particular no lower bound on the exponent beyond
strict positivity is needed. -/
theorem bond_entry {n : ℕ} (p : ℝ) (hp : 0 < p) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : (v (M i j) : ℝ) ≤ Real.exp (logCost v p M) := by
  obtain ⟨d,h⟩ := exists_presentation v M
  unfold logCost
  rw [power_presented v p M d h]
  obtain ⟨A,B,_,_,rfl⟩ := h
  rw [Matrix.mul_apply]
  apply sum_bound v _ _ (Real.exp_pos _).le
  intro k
  rw [Matrix.mul_diagonal,map_mul,map_mul]
  have ha : v ((A.map v.valuationSubring.subtype) i k) ≤ 1 := (A i k).property
  have hb : v ((B.map v.valuationSubring.subtype) k j) ≤ 1 := (B k j).property
  refine le_trans (NNReal.coe_le_coe.mpr
    ((mul_le_of_le_one_right zero_le hb).trans (mul_le_of_le_one_left zero_le ha))) ?_
  by_cases hz : d k = 0
  · rw [hz,map_zero, NNReal.coe_zero]
    exact (Real.exp_pos _).le
  have hk : 0 < (v (d k) : ℝ) := NNReal.coe_pos.mpr (v.pos_iff.mpr hz)
  rw [← Real.log_le_iff_le_exp hk,le_div_iff₀ hp,mul_comm,← Real.log_rpow hk]
  exact Real.log_le_log (Real.rpow_pos_of_pos hk _)
    (single_le_sum (f := fun z => (v (d z) : ℝ)^p)
      (fun z _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _) (mem_univ k))

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type*} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

theorem evaluate_bound (hp : ∀ e, 0 < p e) (a : ∀ x, Q x) :
    (v (evaluate owner r T M a) : ℝ) ≤
      Real.exp ((∑ x, vertex v (T x)) + ∑ e, logCost v (p e) (M e)) := by
  unfold evaluate
  apply sum_bound v _ _ (Real.exp_pos _).le
  intro σ
  rw [map_mul,map_prod,map_prod, NNReal.coe_mul,NNReal.coe_prod,NNReal.coe_prod,
    Real.exp_add,Real.exp_sum,Real.exp_sum]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => NNReal.coe_nonneg _)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact Finset.prod_le_prod₀ (fun x _ => NNReal.coe_nonneg _) fun x _ => vertex_entry v _ _
  · exact Finset.prod_le_prod₀ (fun e _ => NNReal.coe_nonneg _) fun e _ => bond_entry v _ (hp e) _ _ _

/-- Every nonzero physical coefficient supplies a lower bound uniform in all
half-edge gauges. Neither minimality nor nonsingularity is assumed. -/
theorem evaluate_le_cost (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) (G : Moves K r) :
    Real.log (v (evaluate owner r T M a)) ≤ cost v owner r p T M G := by
  rw [Real.log_le_iff_le_exp (NNReal.coe_pos.mpr (v.pos_iff.mpr ha)),
    ← evaluate_gauge owner r T M G a]
  exact evaluate_bound v owner r p _ _ hp a


theorem cost_bddBelow (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) : BddBelow (Set.range (cost v owner r p T M)) :=
  ⟨_,Set.forall_mem_range.mpr (evaluate_le_cost v owner r p T M hp a ha)⟩

/-- Fixed-data gauge infimum over one valued field. Statements about
this real infimum assume some nonzero contracted coefficient. -/
def orbitInf := sInf (Set.range (cost v owner r p T M))

theorem orbitInf_bounds (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) (G : Moves K r) :
    Real.log (v (evaluate owner r T M a)) ≤ orbitInf v owner r p T M ∧
    orbitInf v owner r p T M ≤ cost v owner r p T M G := by
  refine ⟨le_csInf (Set.range_nonempty _) ?_, csInf_le (cost_bddBelow v owner r p T M hp a ha)
    (Set.mem_range_self G)⟩
  exact Set.forall_mem_range.mpr (evaluate_le_cost v owner r p T M hp a ha)

variable {L : Type*} [Field L] [Algebra K L] (w : Valuation L ℝ≥0)

theorem enlarged_lower (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) :
    BddBelow (Set.range (enlarged w owner r p T M)) := by
  apply cost_bddBelow w owner r p _ _ hp a
  rw [map_evaluate]
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha

variable [Algebra.IsAlgebraic K L]

/-- Infimizing over a single algebraic extension is exactly infimizing over
its finite intermediate fields. Nonzero evaluation supplies boundedness. -/
theorem orbitInf_stages (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) :
    orbitInf w owner r p (mapTables (algebraMap K L) owner r T) (mapBonds (algebraMap K L) r M) =
      ⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner r p T M F.val)) :=
  finite_iInf w owner r p T M (enlarged_lower owner r p T M w hp a ha)

/-- For each tolerance, one finite field and one competitor realize a cost
within that tolerance of the infimum. -/
theorem orbitInf_approx (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : FiniteStage K L, ∃ B : Moves F.val r,
      let m := orbitInf w owner r p (mapTables (algebraMap K L) owner r T)
        (mapBonds (algebraMap K L) r M)
      m ≤ stageCost w owner r p T M F.val B ∧ stageCost w owner r p T M F.val B < m + ε :=
  exists_finite_approx w owner r p T M (enlarged_lower owner r p T M w hp a ha) ε hε

omit [Algebra.IsAlgebraic K L] [∀ x, Fintype (Q x)] in
theorem stage_mono {F J : IntermediateField K L} (hle : F ≤ J) :
    Set.range (stageCost w owner r p T M F) ⊆ Set.range (stageCost w owner r p T M J) := by
  rintro _ ⟨B,rfl⟩
  let ψ := (IntermediateField.inclusion hle).toRingHom
  refine ⟨mapMoves ψ r B, ?_⟩
  rw [← stage_value,← stage_value]
  have he : mapMoves (algebraMap J L) r (mapMoves ψ r B) = mapMoves (algebraMap F L) r B := by
    funext h
    apply Units.ext
    rfl
  rw [he]

omit [Algebra.IsAlgebraic K L] [∀ x, Fintype (Q x)] in
theorem stage_subset (F : IntermediateField K L) :
    Set.range (stageCost w owner r p T M F) ⊆ Set.range (enlarged w owner r p T M) := by
  rintro _ ⟨B,rfl⟩
  exact ⟨_,stage_value w owner r p T M F B⟩

/-- After one sufficiently large finite stage, every larger intermediate
field has infimum in the same interval. The last field may be infinite. -/
theorem orbitInf_tail (hp : ∀ e, 0 < p e) (a : ∀ x, Q x)
    (ha : evaluate owner r T M a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : FiniteStage K L, ∀ J : IntermediateField K L, F.val ≤ J →
      let m := orbitInf w owner r p (mapTables (algebraMap K L) owner r T)
        (mapBonds (algebraMap K L) r M)
      m ≤ sInf (Set.range (stageCost w owner r p T M J)) ∧
        sInf (Set.range (stageCost w owner r p T M J)) < m + ε := by
  obtain ⟨F,B,_,hb⟩ := orbitInf_approx owner r p T M w hp a ha ε hε
  refine ⟨F,fun J hJ => ?_⟩
  have hn := enlarged_lower owner r p T M w hp a ha
  have hs := stage_subset owner r p T M w J
  exact ⟨csInf_le_csInf hn (Set.range_nonempty _) hs,
    lt_of_le_of_lt (csInf_le (hn.mono hs)
      (stage_mono owner r p T M w hJ (Set.mem_range_self B))) hb⟩

#print axioms bond_entry
#print axioms evaluate_le_cost
#print axioms cost_bddBelow
#print axioms orbitInf_bounds
#print axioms orbitInf_stages
#print axioms orbitInf_approx
#print axioms orbitInf_tail
end
end SmithGauge
