import SmithGaugeTime

/-! Independent changes of coordinates at every half-edge of a fixed
finite network with perfect pairings. No rooted orientation is required. -/
namespace SmithGauge
open Finset SmithChart SmithVariation SmithEdge SmithEndpoints
open scoped NNReal Matrix
noncomputable section

variable {K V E : Type*} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0)

abbrev Half (E : Type*) := E × Bool
abbrev Ends (owner : Half E → V) (x : V) := {h : Half E // owner h = x}
abbrev Width (owner : Half E → V) (r : E → ℕ) (x : V) (h : Ends owner x) := r h.val.1
abbrev Moves (R : Type*) [CommRing R] (r : E → ℕ) := (h : Half E) → Gauge R (r h.1)
abbrev Sizes (K : Type*) [Field K] (r : E → ℕ) := (h : Half E) → Fin (r h.1) → Kˣ
abbrev Tables (K : Type*) (owner : Half E → V) (r : E → ℕ) (P : V → Type*) :=
  (x : V) → Slot (P x) (Width owner r x) → K
abbrev Bonds (K : Type*) (r : E → ℕ) :=
  (e : E) → Matrix (Fin (r e)) (Fin (r e)) K

variable (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
  {P : V → Type*} [∀ x, Fintype (P x)] (T : Tables K owner r P) (M : Bonds K r)

def move (G : Moves K r) (x : V) :=
  act (fun h : Ends owner x => G h.val) (T x)

def cost (G : Moves K r) :=
  (∑ x, vertex v (move owner r T G x)) +
  ∑ e, logCost v (p e) (pair (M e) (G (e,false)) (G (e,true)))

/-- For the local test only the changes on ends belonging to x are read.
Each pairing changes at one end only. For a graph without loops this
amounts exactly to varying all half-edges at x and fixing all other ends. -/
def star (G : Moves K r) (x : V) :=
  vertex v (move owner r T G x) +
  (∑ e, if owner (e,false) = x then logCost v (p e) (pair (M e) (G (e,false)) 1) else 0) +
  (∑ e, if owner (e,true) = x then logCost v (p e) (pair (M e) 1 (G (e,true))) else 0)

def chart (U W : Moves v.valuationSubring r) (a : Sizes K r) : Moves K r :=
  fun h => iso v (W h) * scale (a h) * iso v (U h)

def tablesIn (U : Moves v.valuationSubring r) : Tables K owner r P :=
  move owner r T (fun h => iso v (U h))

def bondsIn (U : Moves v.valuationSubring r) : Bonds K r :=
  fun e => pair (M e) (iso v (U (e,false))) (iso v (U (e,true)))

def growth (a : Sizes K r) (x : V) : Slot (P x) (Width owner r x) → ℝ :=
  motion v (fun h : Ends owner x => a h.val)

def starPath (U : Moves v.valuationSubring r) (a : Sizes K r) :=
  localCost (fun e => owner (e,false)) (fun e => owner (e,true))
    (fun x => site v (tablesIn v owner r T U x) (growth v owner r a x))
    (fun e => edge (r e) (p e) (path v (bondsIn v r M U e) (dir v (a (e,false))) 0))
    (fun e => edge (r e) (p e) (path v (bondsIn v r M U e) 0 (dir v (a (e,true)))))

def wholePath (U : Moves v.valuationSubring r) (a : Sizes K r) :=
  total (fun x => site v (tablesIn v owner r T U x) (growth v owner r a x))
    (fun e => edge (r e) (p e)
      (path v (bondsIn v r M U e) (dir v (a (e,false))) (dir v (a (e,true)))))

variable (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
include hT hM

omit [Fintype V] in
theorem star_time (U W : Moves v.valuationSubring r) (a c : Sizes K r)
    {t : ℝ} (ht : ∀ h, Times v (a h) (c h) t) (x : V) :
    starPath v owner r p T M U a x t =
      star v owner r p T M (chart v r U W c) x := by
  unfold starPath localCost star
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact vertex_time v (fun h : Ends owner x => U h.val)
      (fun h => W h.val) (T x) (hT x) (fun h => ht h.val)
  · apply sum_congr rfl
    intro e _
    split
    · exact left_time v (hM e) (p e) (U (e,false)) (U (e,true)) (W (e,false)) (ht (e,false))
    · rfl
  · apply sum_congr rfl
    intro e _
    split
    · exact right_time v (hM e) (p e) (U (e,false)) (U (e,true)) (W (e,true)) (ht (e,true))
    · rfl

theorem whole_finish (U W : Moves v.valuationSubring r) (a : Sizes K r) :
    wholePath v owner r p T M U a 1 = cost v owner r p T M (chart v r U W a) := by
  unfold wholePath total cost
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro x _
    exact vertex_finish v (fun h : Ends owner x => U h.val)
      (fun h => W h.val) (T x) (hT x) (fun h => a h.val)
  · intro e _
    exact finish v (hM e) (p e) (U (e,false)) (U (e,true))
      (W (e,false)) (W (e,true)) (a (e,false)) (a (e,true))

omit hT hM [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem chart_one (U : Moves v.valuationSubring r) :
    chart v r U U⁻¹ 1 = 1 := by
  have he (m : ℕ) : scale (1 : Fin m → Kˣ) = 1 := Units.ext (by exact Matrix.diagonal_one)
  funext h
  simp only [chart, Pi.inv_apply, Pi.one_apply, he, map_inv, mul_one, inv_mul_cancel]

omit [Fintype V] in
theorem star_start (U : Moves v.valuationSubring r) (a : Sizes K r) (x : V) :
    starPath v owner r p T M U a x 0 = star v owner r p T M 1 x := by
  have ht (h : Half E) : Times v (a h) ((1 : Sizes K r) h) 0 := by
    intro i
    simp [coeff]
  rw [star_time v owner r p T M hT hM U U⁻¹ a 1 ht x, chart_one]

theorem whole_start (U : Moves v.valuationSubring r) (a : Sizes K r) :
    wholePath v owner r p T M U a 0 = cost v owner r p T M 1 := by
  unfold wholePath total cost
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro x _
    have he := vertex_start v (fun h : Ends owner x => U h.val)
      (T x) (hT x) (fun h => a h.val)
    simpa only [tablesIn,growth,move,Pi.one_apply,act_one] using he
  · intro e _
    have he := start v (hM e) (p e) (U (e,false)) (U (e,true)) (a (e,false)) (a (e,true))
    simpa only [bondsIn,Pi.one_apply,show pair (M e) 1 1 = M e by
      change (1 : Matrix (Fin (r e)) (Fin (r e)) K)ᵀ * M e * 1 = M e
      rw [Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]] using he

/-- The common chart can be selected after the competitor is given. -/
theorem chart_global (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (ht : ∀ U a x t, t ∈ Set.Icc (0:ℝ) 1 →
      starPath v owner r p T M U a x 0 ≤ starPath v owner r p T M U a x t)
    (G : Moves K r) :
    cost v owner r p T M 1 ≤ cost v owner r p T M G := by
  choose W U a hG using fun h => factor v (G h)
  have he : G = chart v r U W a := funext hG
  rw [he,← whole_start v owner r p T M hT hM U a,← whole_finish v owner r p T M hT hM]
  have hw (x : V) := act_nonzero
    (fun h : Ends owner x => iso v (U h.val)) (hT x)
  have hm (e : E) := pair_det (hM e) (iso v (U (e,false))) (iso v (U (e,true)))
  refine chartMinimum v (fun e => owner (e,false)) (fun e => owner (e,true))
    (tablesIn v owner r T U) hw (growth v owner r a) r hn p hp (bondsIn v r M U) hm
    (fun e => dir v (a (e,false))) (fun e => dir v (a (e,true))) ?_
  exact ht U a

/-- All independent basis and length changes at all half-edges are
covered by the incident tests, when all real log lengths are realized.
The initial vertex tables and edge matrices need not be diagonal. -/
theorem local_to_global (hv : AllLengths v) (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hmin : ∀ x G, star v owner r p T M 1 x ≤ star v owner r p T M G x)
    (G : Moves K r) :
    cost v owner r p T M 1 ≤ cost v owner r p T M G := by
  apply chart_global v owner r p T M hT hM hn hp _ G
  intro U a x t _
  choose c hc using fun h => time_exists v hv (a h) t
  rw [star_start v owner r p T M hT hM, star_time v owner r p T M hT hM U U a c hc x]
  exact hmin x _

omit hT hM

/-- Only the gauges located at one vertex are changed. -/
def mask (x : V) (G : Moves K r) : Moves K r :=
  fun h => if owner h = x then G h else 1

omit [Fintype V] [∀ x, Fintype (P x)] in
theorem move_mask (x y : V) (G : Moves K r) :
    move owner r T (mask owner r x G) y =
      if y = x then move owner r T G y else move owner r T 1 y := by
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    have he : (fun i : Ends owner x => mask owner r x G i.val) =
        (fun i : Ends owner x => G i.val) :=
      funext fun i => ite_eq_left i.property
    unfold move
    rw [he]
  · rw [ite_eq_right h]
    have he : (fun i : Ends owner y => mask owner r x G i.val) =
        (fun i : Ends owner y => (1 : Moves K r) i.val) := by
      funext i
      exact ite_eq_right (fun he => h (i.property.symm.trans he))
    unfold move
    rw [he]

omit [∀ x, Fintype (P x)] in
/-- On a loop-free network all other vertex and edge costs cancel. -/
theorem mask_diff (hne : ∀ e, owner (e,false) ≠ owner (e,true)) (x : V) (G : Moves K r) :
    cost v owner r p T M (mask owner r x G) - cost v owner r p T M 1 =
    star v owner r p T M G x - star v owner r p T M 1 x := by
  have ht : (∑ y, vertex v (move owner r T (mask owner r x G) y)) -
      (∑ y, vertex v (move owner r T 1 y)) =
      vertex v (move owner r T G x) - vertex v (move owner r T 1 x) := by
    rw [← sum_sub_distrib,sum_eq_single x]
    · rw [move_mask,ite_eq_left rfl]
    · intro y _ h
      rw [move_mask,ite_eq_right h,sub_self]
    · simp
  unfold cost star
  rw [add_sub_add_comm, ht, add_sub_add_comm
    (vertex v (move owner r T G x) + _) _ (vertex v (move owner r T 1 x) + _),
    add_sub_add_comm (vertex v (move owner r T G x)) _ (vertex v (move owner r T 1 x)),
    add_assoc]
  apply congrArg (fun z : ℝ => vertex v (move owner r T G x) - vertex v (move owner r T 1 x) + z)
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : owner (e,false) = x
  · have hh : owner (e,true) ≠ x := fun he => hne e (h.trans he.symm)
    simp [mask,h,hh]
  · by_cases hh : owner (e,true) = x <;> simp [mask,h,hh]

include hT hM in
theorem optimal_iff (hv : AllLengths v) (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) :
    (∀ G, cost v owner r p T M 1 ≤ cost v owner r p T M G) ↔
      (∀ x G, star v owner r p T M 1 x ≤ star v owner r p T M G x) := by
  refine ⟨?_, local_to_global v owner r p T M hT hM hv hn hp⟩
  intro hall x G
  rw [← sub_nonneg, ← mask_diff v owner r p T M hne]
  exact sub_nonneg.mpr (hall _)

#print axioms star_time
#print axioms whole_finish
#print axioms local_to_global
#print axioms mask_diff
#print axioms optimal_iff
end
end SmithGauge
