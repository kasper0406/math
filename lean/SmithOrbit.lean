import SmithContraction

/-! The Smith cost depends on the choice of half-edge bases. Its *range*
and the criterion for a minimizer admit a change of origin. -/
namespace SmithGauge
open scoped NNReal
noncomputable section

variable {K V E : Type*} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type*} (T : Tables K owner r Q) (M : Bonds K r)

def moveBonds (G : Moves K r) : Bonds K r :=
  fun e => pair (M e) (G (e,false)) (G (e,true))

theorem cost_mul (G H : Moves K r) :
    cost v owner r p (move owner r T G) (moveBonds r M G) H =
      cost v owner r p T M (H * G) := by
  unfold cost move moveBonds
  simp only [Pi.mul_apply, pair_mul, act_mul]

/-- Every competitor in the new coordinates corresponds to a competitor
in the old coordinates and conversely. No existence of optima is needed. -/
theorem cost_range (G : Moves K r) :
    Set.range (cost v owner r p (move owner r T G) (moveBonds r M G)) =
      Set.range (cost v owner r p T M) := by
  ext z
  constructor
  · rintro ⟨H,rfl⟩
    exact ⟨H * G,(cost_mul v owner r p T M G H).symm⟩
  · rintro ⟨H,rfl⟩
    exact ⟨H * G⁻¹,by rw [cost_mul,inv_mul_cancel_right]⟩

theorem optimal_move (G : Moves K r) :
    (∀ H, cost v owner r p T M G ≤ cost v owner r p T M H) ↔
    (∀ H, cost v owner r p (move owner r T G) (moveBonds r M G) 1 ≤
          cost v owner r p (move owner r T G) (moveBonds r M G) H) := by
  simp only [cost_mul, one_mul]
  refine ⟨fun h H => h (H * G),fun h H => ?_⟩
  simpa only [inv_mul_cancel_right] using h (H * G⁻¹)

variable [∀ x, Fintype (Q x)]

/-- Test any proposed minimizer by testing a star at a time in its own bases. -/
theorem optimal_move_iff (G : Moves K r) (hv : DivisibleLengths v)
    (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
    (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) :
    (∀ H, cost v owner r p T M G ≤ cost v owner r p T M H) ↔
    (∀ x H, star v owner r p (move owner r T G) (moveBonds r M G) 1 x ≤
            star v owner r p (move owner r T G) (moveBonds r M G) H x) := by
  rw [optimal_move]
  exact divisible_iff v owner r p _ _
    (fun x => act_nonzero _ (hT x)) (fun e => pair_det (hM e) _ _) hv hn hp hne

variable {L : Type*} [Field L]

omit [Fintype V] [∀ x, Fintype (Q x)] in
theorem map_move (φ : K →+* L) (G : Moves K r) :
    mapTables φ owner r (move owner r T G) =
      move owner r (mapTables φ owner r T) (mapMoves φ r G) :=
  funext fun x => (map_act φ (T x) (fun h : Ends owner x => G h.val)).symm

omit [Fintype E] [DecidableEq E] in
theorem map_moveBonds (φ : K →+* L) (G : Moves K r) :
    mapBonds φ r (moveBonds r M G) =
      moveBonds r (mapBonds φ r M) (mapMoves φ r G) :=
  funext fun e => (map_pair φ (M e) (G (e,false)) (G (e,true))).symm

variable [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation L ℝ≥0)

/-- Test the identity move at each vertex over every finite
intermediate extension of the field carrying the input data. -/
def finiteStars : Prop :=
  ∀ x (F : FiniteStage K L) (B : Moves F.val r),
    star (w.comap (algebraMap F.val L)) owner r p
      (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) 1 x ≤
    star (w.comap (algebraMap F.val L)) owner r p
      (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) B x

/-- For a competitor defined over F, compare globally against every finite
stage over K. Equivalently, test single vertices over finite stages over F.
Every ambient competitor can be presented this way by `finite_moves`. -/
theorem finite_optimal_move_iff (F : FiniteStage K L) (G : Moves F.val r)
    (hw : DivisibleLengths w) (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
    (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) :
    (∀ (S : FiniteStage K L) (H : Moves S.val r),
      stageCost w owner r p T M F.val G ≤ stageCost w owner r p T M S.val H) ↔
    finiteStars owner r p
      (move owner r (mapTables (algebraMap K F.val) owner r T) G)
      (moveBonds r (mapBonds (algebraMap K F.val) r M) G) w := by
  let : Algebra.IsAlgebraic F.val L :=
    Algebra.IsAlgebraic.tower_top (K := K) F.val
  have ht (x : V) :
      ∃ i, move owner r (mapTables (algebraMap K F.val) owner r T) G x i ≠ 0 := by
    refine act_nonzero _ ?_
    obtain ⟨i,hi⟩ := hT x
    exact ⟨i,(map_ne_zero_iff _ (algebraMap K F.val).injective).mpr hi⟩
  have hm (e : E) :
      (moveBonds r (mapBonds (algebraMap K F.val) r M) G e).det ≠ 0 := by
    refine pair_det ?_ _ _
    change ((algebraMap K F.val).mapMatrix (M e)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap K F.val).injective).mpr (hM e)
  rw [finiteStars, ← finite_local_iff w owner r p _ _ hw ht hm hn hp hne,
    ← finite_minimum, enlarged, map_move, map_moveBonds, ← optimal_move]
  change _ ↔ ∀ B, enlarged w owner r p T M (mapMoves (algebraMap F.val L) r G) ≤
    enlarged w owner r p T M B
  rw [stage_value]
  constructor
  · intro h B
    obtain ⟨S,H,rfl⟩ := finite_moves K B
    rw [stage_value]
    exact h S H
  · intro h S H
    rw [← stage_value w owner r p T M S.val H]
    exact h _

#print axioms cost_mul
#print axioms cost_range
#print axioms optimal_move
#print axioms optimal_move_iff
#print axioms map_move
#print axioms map_moveBonds
#print axioms finite_optimal_move_iff
end
end SmithGauge
