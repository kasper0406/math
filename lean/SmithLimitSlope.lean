import SmithLimitValue

/-! Convexity turns the price comparison into a right derivative test.
The derivative exists here as a finite real number. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)

def sec (f : ℝ → ℝ) (H t : ℝ) := (f t - H) / t

def tangent (f : ℝ → ℝ) (H : ℝ) := sInf (sec f H '' Set.Ioi 0)

structure FirstOrder (f : ℝ → ℝ) (H d : ℝ) : Prop where
  bound : ∀ t : ℝ, 0 < t → H + t*d ≤ f t
  tends : Tendsto (sec f H) (𝓝[>] 0) (𝓝 d)

theorem slope_mono {f : ℝ → ℝ} {H : ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 H)) : MonotoneOn (sec f H) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : (f x - H) / (x-0) ≤ (f y - f x) / (y-x) := by
    refine le_of_tendsto ((ht.const_sub _).div (hid.const_sub _) (by linarith : x-0 ≠ 0)) ?_
    filter_upwards [self_mem_nhdsWithin,hid.eventually (gt_mem_nhds hx')] with z hz hz'
    exact hf.slope_mono_adjacent hz hy hz' hxy
  rw [sub_zero,div_le_div_iff₀ hx' (sub_pos.mpr hxy)] at hu
  rw [sec,sec,div_le_div_iff₀ hx' hy']
  linarith

theorem first_order {f : ℝ → ℝ} {H a : ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 H)) (ha : ∀ t, 0 < t → H + t*a ≤ f t) :
    FirstOrder f H (tangent f H) ∧ a ≤ tangent f H := by
  have hm := slope_mono hf ht
  have hl : a ∈ lowerBounds (sec f H '' Set.Ioi 0) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [sec,le_div_iff₀ hx]
    linarith [ha x hx]
  have hb (t) (h : 0 < t) : tangent f H ≤ sec f H t :=
    csInf_le ⟨a,hl⟩ ⟨t,h,rfl⟩
  have hne : (sec f H '' Set.Ioi 0).Nonempty := ⟨_,1,by simp,rfl⟩
  refine ⟨⟨?_,?_⟩,le_csInf hne hl⟩
  · intro t h
    have hg := hb t h
    rw [sec,le_div_iff₀ h] at hg
    linarith
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro b h
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact h.trans_le (hb x hx)
    · intro b h
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := exists_lt_of_csInf_lt hne h
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < z from hz))] with x hx hxz
      exact (hm hx hz (le_of_lt hxz)).trans_lt he

#print axioms first_order

end
end SmithGauge.Limit
