import SmithGaugeDense

/-! Transport of fixed networks along isometric field embeddings.
An old competitor keeps its exact value. The larger field may allow
additional competitors, so the two infima need not be equal. -/
namespace SmithGauge
open Matrix SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K L : Type*} [Field K] [Field L]
    (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0) (φ : K →+* L)
    (hφ : ∀ x, w (φ x) = v x)

/-- Restrict an isometric field embedding to the valuation rings. -/
def mapRing : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨φ x, by
    rw [w.mem_valuationSubring_iff,hφ]
    exact x.property⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_one' := Subtype.ext (map_one φ)
  map_add' x y := Subtype.ext (map_add φ (x : K) (y : K))
  map_mul' x y := Subtype.ext (map_mul φ (x : K) (y : K))

variable {I : Type*} [Fintype I] [DecidableEq I]

include hφ in
theorem map_presentation (M : Matrix I I K) (d : I → K) (h : Presents v M d) :
    Presents w (M.map φ) (φ ∘ d) := by
  obtain ⟨A,B,⟨U,hu⟩,⟨V,hv⟩,rfl⟩ := h
  let f := mapRing v w φ hφ
  refine ⟨A.map f,B.map f,⟨U.map f,?_⟩,⟨V.map f,?_⟩,?_⟩
  · rw [← Matrix.map_mul, hu]
    exact f.mapMatrix.map_one
  · rw [← Matrix.map_mul, hv]
    exact f.mapMatrix.map_one
  · have hd : (Matrix.diagonal d).map φ = Matrix.diagonal (φ ∘ d) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [Matrix.map_mul,Matrix.map_mul,hd]
    rfl

include hφ in
theorem map_power (p : ℝ) (M : Matrix I I K) :
    power w p (M.map φ) = power v p M := by
  obtain ⟨d,h⟩ := exists_presentation v M
  rw [power_presented w p _ _ (map_presentation v w φ hφ M d h),power_presented v p M d h]
  simp only [Function.comp_apply,hφ]

variable {n : ℕ}

def mapGauge : Gauge K n →* Gauge L n := Units.map φ.mapMatrix.toMonoidHom

theorem map_pair (M : Matrix (Fin n) (Fin n) K) (G H : Gauge K n) :
    pair (M.map φ) (mapGauge φ G) (mapGauge φ H) = (pair M G H).map φ := by
  unfold pair
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map]
  rfl

variable {D P : Type*} {m : D → ℕ}

theorem map_act [Fintype D] [DecidableEq D] (T : Slot P m → K) (G : ∀ i, Gauge K (m i)) :
    act (fun i => mapGauge φ (G i)) (φ ∘ T) = φ ∘ act G T := by
  funext x
  simp only [act,Function.comp_apply,map_sum,map_mul,map_prod]
  rfl

include hφ in
theorem map_vertex (T : Slot P m → K) :
    vertex w (φ ∘ T) = vertex v T := by
  simp only [vertex,SmithChart.site,SmithVariation.logMax,Function.comp_apply,hφ]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
  {Q : V → Type*} (T : Tables K owner r Q) (M : Bonds K r)

def mapTables : Tables L owner r Q := fun x => φ ∘ T x
def mapBonds : Bonds L r := fun e => (M e).map φ
def mapMoves : Moves K r → Moves L r := fun G h => mapGauge φ (G h)

include hφ in
theorem map_cost (G : Moves K r) :
    cost w owner r p (mapTables φ owner r T) (mapBonds φ r M) (mapMoves φ r G) =
      cost v owner r p T M G := by
  unfold cost move mapTables mapBonds mapMoves logCost
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro x _
    rw [map_act φ (T x) (fun h : Ends owner x => G h.val),map_vertex v w φ hφ]
  · intro e _
    rw [map_pair,map_power v w φ hφ]

omit [Fintype V] in
include hφ in
theorem map_star (G : Moves K r) (x : V) :
    star w owner r p (mapTables φ owner r T) (mapBonds φ r M) (mapMoves φ r G) x =
      star v owner r p T M G x := by
  unfold star move mapTables mapBonds mapMoves logCost
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_))
    (Finset.sum_congr rfl ?_)
  · rw [map_act φ (T x) (fun h : Ends owner x => G h.val),map_vertex v w φ hφ]
  · intro e _
    rw [← map_one (mapGauge (n := r e) φ),map_pair,map_power v w φ hφ]
  · intro e _
    rw [← map_one (mapGauge (n := r e) φ),map_pair,map_power v w φ hφ]

include hφ in
/-- Each old attainable value persists exactly in the larger orbit. -/
theorem range_subset :
    Set.range (cost v owner r p T M) ⊆
      Set.range (cost w owner r p (mapTables φ owner r T) (mapBonds φ r M)) := by
  rintro _ ⟨G,rfl⟩
  exact ⟨mapMoves φ r G,map_cost v w φ hφ owner r p T M G⟩

include hφ in
theorem minimum_descends (G : Moves K r)
    (h : ∀ H, cost w owner r p (mapTables φ owner r T) (mapBonds φ r M) (mapMoves φ r G)
      ≤ cost w owner r p (mapTables φ owner r T) (mapBonds φ r M) H) :
    ∀ H, cost v owner r p T M G ≤ cost v owner r p T M H := by
  intro H
  rw [← map_cost v w φ hφ owner r p T M G,← map_cost v w φ hφ owner r p T M H]
  exact h _

include hφ in
theorem infimum_le
    (hb : BddBelow (Set.range (cost w owner r p (mapTables φ owner r T) (mapBonds φ r M)))) :
    sInf (Set.range (cost w owner r p (mapTables φ owner r T) (mapBonds φ r M))) ≤
      sInf (Set.range (cost v owner r p T M)) :=
  csInf_le_csInf hb (Set.range_nonempty _) (range_subset v w φ hφ owner r p T M)

include hφ in
/-- Local minimality against all gauges of an extension with divisible
log lengths certifies the original network against all ground-field gauges.
The ground field need not have divisible log lengths. -/
theorem local_certificate_descends [∀ x, Fintype (Q x)] (hw : DivisibleLengths w)
    (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
    (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hmin : ∀ x G, star v owner r p T M 1 x ≤
      star w owner r p (mapTables φ owner r T) (mapBonds φ r M) G x) :
    ∀ G, cost v owner r p T M 1 ≤ cost v owner r p T M G := by
  have he : mapMoves φ r 1 = 1 := funext fun _ => map_one _
  have ht (x : V) : ∃ i, mapTables φ owner r T x i ≠ 0 := by
    obtain ⟨i,hi⟩ := hT x
    exact ⟨i,(map_ne_zero_iff φ φ.injective).mpr hi⟩
  have hm (e : E) : (mapBonds φ r M e).det ≠ 0 := by
    change (φ.mapMatrix (M e)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff φ φ.injective).mpr (hM e)
  apply minimum_descends v w φ hφ owner r p T M 1
  rw [he]
  refine divisible_global w owner r p _ _ ht hm hw hn hp ?_
  intro x G
  have hs := map_star v w φ hφ owner r p T M 1 x
  rw [he] at hs
  rw [hs]
  exact hmin x G

#print axioms map_presentation
#print axioms map_power
#print axioms map_act
#print axioms map_cost
#print axioms map_star
#print axioms minimum_descends
#print axioms infimum_le
#print axioms local_certificate_descends
end
end SmithGauge
