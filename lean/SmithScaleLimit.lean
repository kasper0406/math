import SmithScaleRate
import Mathlib.Analysis.Convex.Slope

/-! Convexity, monotonicity and a finite limit at zero for the excess
over the log coefficient norm. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

open Filter Topology

theorem bounded_anti {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (C : ℝ) (hc : ∀ l, 0 < l → f l ≤ C) : AntitoneOn f (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra! h
  have hp : 0 < (f y-f x)/(y-x) := div_pos (by linarith) (by linarith)
  let t := (C+1-f y)/((f y-f x)/(y-x))
  have ht : 0 < t := div_pos (by linarith [hc y hy]) hp
  have h' : 0 < y := hy
  have he := hf.slope_mono_adjacent hx (show y+t ∈ Set.Ioi 0 from add_pos h' ht) hxy
    (lt_add_of_pos_right _ ht)
  rw [add_sub_cancel_left,le_div_iff₀ ht] at he
  have hu : (f y-f x)/(y-x)*t = C+1-f y := mul_div_cancel₀ _ hp.ne'
  linarith [hc (y+t) (add_pos h' ht)]

theorem anti_limit {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0))
    (C : ℝ) (hc : ∀ l, 0 < l → f l ≤ C) :
    ∃ L, L ≤ C ∧ (∀ l, 0 < l → f l ≤ L) ∧ Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hne : (f '' Set.Ioi 0).Nonempty := ⟨f 1,1,by simp,rfl⟩
  have hd : ∀ z ∈ f '' Set.Ioi 0, z ≤ C := by
    rintro _ ⟨l,hl,rfl⟩
    exact hc l hl
  have hu (z) (hz : 0 < z) : f z ≤ sSup (f '' Set.Ioi 0) :=
    le_csSup ⟨C,hd⟩ ⟨z,hz,rfl⟩
  refine ⟨_,csSup_le hne hd,hu,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < z from hz))] with l hl hl'
    exact he.trans_le (hf hl hz (le_of_lt hl'))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact (hu l hl).trans_lt ha

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable (w : E → ℝ) (F : (∀ x,Q x) → K)

def excess (i : ∀ x,Q x) (l : ℝ) := rate v owner w F l - l * Real.log (v (F i))

theorem TreeIncidence.excess_bounds (h : TreeIncidence owner)
    (D : E → V → Bool) (hd : ∀ e, Separates owner e (D e)) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (F j) ≤ v (F i)) (l : ℝ) (hl : 0 < l) :
    0 ≤ excess v owner w F i l ∧
      excess v owner w F i l ≤ ∑ e, w e * Real.log (cutSizes F D e) := by
  have hu := h.envelope v owner F w l D hd hw hl i hi hm
  rw [treePrice_nonzero v owner F w l (fun he => hi (congrFun he _)),
    WithBot.coe_le_coe,WithBot.coe_le_coe] at hu
  unfold excess rate
  constructor <;> linarith [hu.1,hu.2]

theorem TreeIncidence.excess_anti (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0)
    (hm : ∀ j, v (F j) ≤ v (F i)) : AntitoneOn (excess v owner w F i) (Set.Ioi 0) := by
  choose D hd using h.cuts
  refine bounded_anti ?_ _ (fun l hl => (h.excess_bounds v owner w F D hd hw i hi hm l hl).2)
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hu := (h.convex_rate v owner w F hv hw i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul,excess] at *
  linarith

theorem TreeIncidence.local_limit (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (F j) ≤ v (F i)) :
    ∃ L, (∀ l, 0 < l → rate v owner w F l ≤ L + l * Real.log (v (F i))) ∧
      Tendsto (rate v owner w F) (𝓝[>] 0) (𝓝 L) := by
  choose D hd using h.cuts
  obtain ⟨L,_,hu,ht⟩ := anti_limit (h.excess_anti v owner w F hv hw i hi hm) _
    (fun l hl => (h.excess_bounds v owner w F D hd hw i hi hm l hl).2)
  refine ⟨L,fun l hl => sub_le_iff_le_add.mp (hu l hl),?_⟩
  have ht' : Tendsto (fun l : ℝ => l * Real.log (v (F i))) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)
    simpa using hu.mul_const (Real.log (v (F i)))
  simpa only [excess,sub_add_cancel, add_zero] using ht.add ht'

end
end SmithGauge
