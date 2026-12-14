import BatchedWalks
/-! An actual simple graph, even if the full edge order is given for free. -/
noncomputable section
namespace Batches
open Filter Topology
variable {E I : Type} {r b : ℕ}

def halves (δ : Vec E) : Vec E →ᵃ[ℝ] Vec (E × Bool) where
  toFun x p := if p.2 then 1 + δ p.1 else x p.1 + (1 - δ p.1)
  linear :=
    { toFun := fun x p => if p.2 then 0 else x p.1
      map_add' := by intro u v; funext p; cases h : p.2 <;> simp [h]
      map_smul' := by intro c v; funext p; cases h : p.2 <;> simp [h] }
  map_vadd' := by intro u v; funext p; cases h : p.2 <;> simp [h,add_assoc]

def Band (ε : ℝ) (w : Vec E) := ∀ i, 0 < w i ∧ 1-ε < w i ∧ w i < 1+ε

def Same (u w : Vec E) := ∀ i j, u i < u j ↔ w i < w j

theorem offsets [Fintype E] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : Vec E, Function.Injective (halves δ 0) ∧ Band ε (halves δ 0) := by
  let j := Fintype.equivFin E
  let d := min 1 ε / ((Fintype.card E:ℝ) + 1)
  have hd : 0 < d := div_pos (lt_min zero_lt_one he) (by positivity)
  let δ : Vec E := fun e => ((j e).val + 1 : ℝ) * d
  have pos (e : E) : 0 < δ e := by unfold δ; positivity
  have bound (e : E) : δ e < min 1 ε := by
    calc
      _ < ((Fintype.card E:ℝ) + 1) * d := by
        exact mul_lt_mul_of_pos_right (by gcongr; exact (j e).isLt) hd
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have inj : Function.Injective δ := by
    intro x y h
    apply j.injective
    apply Fin.ext
    have eq := mul_right_cancel₀ hd.ne' h
    exact_mod_cast add_right_cancel eq
  refine ⟨δ,?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,k⟩
    have hx := pos x
    have hy := pos y
    cases i <;> cases k <;> simp [halves] <;> intro h
    all_goals first | exact inj h | exfalso; linarith
  · rintro ⟨x,i⟩
    obtain ⟨hu,hv⟩ := lt_min_iff.mp (bound x)
    cases i <;> simp [halves] <;> constructor <;> first | linarith [pos x] | constructor <;> linarith [pos x]

theorem ordered [Fintype E] {ε : ℝ} {w : Vec E} (hinj : Function.Injective w)
    (hw : Band ε w) : ∀ᶠ y in 𝓝 w, Band ε y ∧ Same w y := by
  have cmp : ∀ᶠ y : Vec E in 𝓝 w, ∀ i j, w i < w j → y i < y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : w i < w j
    · have op : IsOpen {v : Vec E | v i < v j} := isOpen_lt (continuous_apply i) (continuous_apply j)
      exact (op.eventually_mem h).mono fun _ hc _ => hc
    · simp [h]
  refine Filter.Eventually.and ?_ (cmp.mono ?_)
  · refine eventually_all.mpr fun i => ?_
    obtain ⟨h0,h1,h2⟩ := hw i
    exact ((continuous_apply i).tendsto w).eventually
      ((eventually_gt_nhds h0).and ((eventually_gt_nhds h1).and (eventually_lt_nhds h2)))
  · intro y hy i j
    refine ⟨hy i j,fun h => ?_⟩
    rcases lt_trichotomy (w i) (w j) with lt|eq|gt
    · exact lt
    · exact (h.ne (congrArg y (hinj eq))).elim
    · exact (h.not_gt (hy _ _ gt)).elim

theorem translated (a : Alg (E × Bool) r) (δ x : Vec E) (M d c : ℝ) :
    ((a.pull (halves δ)).offset c).score M x d = a.score M (halves δ x) (d+c) := by
  simp [Alg.score, Alg.offset_run, Alg.pull_run, sub_eq_iff_eq_add]

/-- Comparison/error tradeoff on a single input shared by all random seeds.
rev=false is directed, rev=true permits both orientations of each edge. -/
theorem graph_tradeoff (hb : 0 < b) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (G : Net (Vars b r × Bool)) (w₀ : Vec (Vars b r × Bool)),
      G.Simple ∧ Fintype.card G.V ≤ Fintype.card (Vars b r × Bool) ∧
      Fintype.card (Vars b r × Bool) = 4 * (2*b)^r ∧
      Function.Injective w₀ ∧ Band ε w₀ ∧
      ∀ (I : Type) [Fintype I] (a : I → Alg (Vars b r × Bool) r)
        (p : I → ℝ), (∀ i, 0 ≤ p i) →
        ∃ (w : Vec (Vars b r × Bool)) (d : ℝ), Band ε w ∧ Same w₀ w ∧
          (∀ rev, G.Exact w rev d) ∧
          (∑ i, p i * (4:ℝ)^b) ≤ ∑ i, p i * (a i).score (4^b) w d := by
  obtain ⟨G,hg,n,ok⟩ := Net.exists_net hb r
  obtain ⟨δ,inj,band⟩ := offsets (E := Vars b r) he
  refine ⟨G.double,halves δ 0,G.double_simple hg,?_,?_,inj,band,?_⟩
  · change Fintype.card (G.V ⊕ Vars b r) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  · rw [Fintype.card_prod,var_count,Fintype.card_bool]
    ring
  · intro I _ a p hp
    let c := (b:ℝ)^r * 2
    let a' := fun i => ((a i).pull (halves δ)).offset c
    have near := ((halves δ).continuous_of_finiteDimensional.tendsto 0).eventually
      (ordered inj band)
    obtain ⟨x, ⟨hw,same⟩,le⟩ := round_bound hb r I a' p hp _ near
    let w := halves δ x
    have nonneg (e) : 0 ≤ w e := (hw e).1.le
    have half (e) : w (e,false) + w (e,true) = x e + 2 := by
      simp [w,halves]
      ring
    refine ⟨w,dist b r x + c, hw, same, ?_, ?_⟩
    · apply G.double.cert_exact
      apply G.double_cert nonneg
      simp only [half]
      rw [← dist_const b r x 2]
      apply ok
      intro e
      rw [← half]
      exact add_nonneg (nonneg _) (nonneg _)
    · simpa only [a',translated] using le

#print axioms Alg.offset_run
#print axioms offsets
#print axioms ordered
#print axioms translated
#print axioms graph_tradeoff
end Batches
