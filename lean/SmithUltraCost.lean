import SmithUltraPower
import SmithCostBound

/-! Continuity of the full network cost along the chosen ultrafilter. -/
namespace SmithGauge.Ultra
open Filter Topology Matrix Finset
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {L P : Type} [Fintype L] [DecidableEq L] {s : L → ℕ}

omit [DecidableEq L] in
theorem vertex_limit [Fintype P] (T : Slot P s → Seq v) (h : ∃ x, proj v (T x) ≠ 0) :
    Tendsto (fun n => vertex v (atN v n ∘ T)) U
      (𝓝 (vertex (norm v) (proj v ∘ T))) := by
  classical
  obtain ⟨x,hx⟩ := h
  have he : ∀ᶠ n in U, ∃ i, ∀ j, v (atN v n (T j)) ≤ v (atN v n (T i)) := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => v (atN v n (T j))) ⟨x,mem_univ _⟩
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  obtain ⟨i,hi⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun i n => ∀ j, v (atN v n (T j)) ≤ v (atN v n (T i)))).mp he
  have hm (j) : val v (T j) ≤ val v (T i) :=
    le_of_tendsto_of_tendsto (tends v (T j)) (tends v (T i)) (hi.mono fun _ h => h j)
  have hp : 0 < val v (T i) := ((norm v).pos_iff.mpr hx).trans_le (hm x)
  have heq : vertex (norm v) (proj v ∘ T) = Real.log (val v (T i)) :=
    vertex_of_max (norm v) (proj v ∘ T) i hp hm
  rw [heq]
  refine ((NNReal.tendsto_coe.mpr (tends v (T i))).log (NNReal.coe_pos.mpr hp).ne').congr' ?_
  filter_upwards [hi,(tends v (T i)).eventually (lt_mem_nhds hp)] with n hn hn'
  exact (vertex_of_max v (atN v n ∘ T) i hn' hn).symm

variable {F : Type} [Field F] (φ : Seq v →+* F)

def seqAct (G : ∀ l, Gauge (Seq v) (s l)) (T : Slot P s → K) (x : Slot P s) : Seq v :=
  ∑ y : ∀ i, Fin (s i), (∏ i, (G i).val (x.2 i) (y i)) * const v (T (x.1,y))

theorem eval_act (G : ∀ l, Gauge (Seq v) (s l)) (T : Slot P s → K) :
    φ ∘ seqAct v G T =
      act (fun l => applyGauge φ (G l)) (φ ∘ const v ∘ T) := by
  funext x
  simp only [Function.comp_apply,seqAct,act,map_sum,map_mul,map_prod]
  rfl

theorem act_limit [Fintype P] (G : ∀ l, Gauge (Seq v) (s l)) (T : Slot P s → K)
    (h : ∃ i, T i ≠ 0) :
    Tendsto (fun n => vertex v (act (fun l => applyGauge (atN v n) (G l)) T)) U
      (𝓝 (vertex (norm v) (act (fun l => applyGauge (proj v) (G l)) (emb v ∘ T)))) := by
  have hn : ∃ x, proj v (seqAct v G T x) ≠ 0 := by
    change ∃ x, (proj v ∘ seqAct v G T) x ≠ 0
    rw [eval_act]
    obtain ⟨i,hi⟩ := h
    exact act_nonzero _ ⟨i,(map_ne_zero_iff _ (emb v).injective).mpr hi⟩
  have hL := vertex_limit v (seqAct v G T) hn
  simp only [eval_act] at hL
  exact hL

variable {m : ℕ}

def seqPair (M : Sq K m) (G H : Gauge (Seq v) m) :=
  G.invᵀ * (const v).mapMatrix M * H.inv

theorem eval_pair (M : Sq K m) (G H : Gauge (Seq v) m) :
    φ.mapMatrix (seqPair v M G H) =
      pair (M.map (φ.comp (const v))) (applyGauge φ G) (applyGauge φ H) := by
  rw [seqPair,map_mul,map_mul]
  rfl

theorem pair_limit (M : Sq K m) (G H : Gauge (Seq v) m) {p : ℝ} (hp : 0 < p) (h : M ≠ 0) :
    Tendsto (fun n => logCost v p (pair M (applyGauge (atN v n) G) (applyGauge (atN v n) H))) U
      (𝓝 (logCost (norm v) p (pair (M.map (emb v)) (applyGauge (proj v) G)
        (applyGauge (proj v) H)))) := by
  have hn : (proj v).mapMatrix (seqPair v M G H) ≠ 0 := by
    rw [eval_pair]
    intro he
    let A := applyGauge (proj v) G
    let B := applyGauge (proj v) H
    have hh := pair_mul (M.map (emb v)) A⁻¹ B⁻¹ A B
    change pair (M.map (emb v)) A B = 0 at he
    rw [he,inv_mul_cancel,inv_mul_cancel] at hh
    simp [pair] at hh
    apply h
    ext i j
    have h0 := congrArg (fun N => N i j) hh
    exact (emb v).injective (by simpa using h0)
  have hL := log_limit v (seqPair v M G H) hp hn
  simp only [eval_pair] at hL
  exact hL

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

def evalMoves (G : Moves (Seq v) r) : Moves F r := fun h => applyGauge φ (G h)

theorem cost_limit (hp : ∀ e, 0 < p e) (ht : ∀ x, ∃ i, T x i ≠ 0)
    (hm : ∀ e, M e ≠ 0) (G : Moves (Seq v) r) :
    Tendsto (fun n => cost v owner r p T M (evalMoves v (atN v n) r G)) U
      (𝓝 (cost (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M)
        (evalMoves v (proj v) r G))) := by
  exact (tendsto_finsetSum univ fun x _ =>
    act_limit v (fun h : Ends owner x => G h.val) (T x) (ht x)).add
    (tendsto_finsetSum univ fun e _ =>
      pair_limit v (M e) (G (e,false)) (G (e,true)) (hp e) (hm e))

#print axioms vertex_limit
#print axioms pair_limit
#print axioms cost_limit
end
end SmithGauge.Ultra
