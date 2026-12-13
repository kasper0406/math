import GrowthFinish
import GrowthLeg
import GrowthShuffle
import GrowthEnergy
import GrowthRetain

/-! Assembly of the projected overlap estimate. Only the third arm
is used to select the retained sum. The two remaining arms are tested
against the resulting weights, chosen after the projections. -/
namespace GrowthAssembly
open Matrix GrowthFrame GrowthLeg GrowthLow GrowthCyclic GrowthTranspose GrowthCaps
  GrowthShuffle GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

private theorem residual_scale {n D : ℝ} (hn : 0 < n) (hd : 0 < D) :
    12 * Real.sqrt (8*n*(2728*D)) ≤ 1800 * Real.sqrt (n*D) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [mul_pos hn hd]

/-- The measured loss on the third factor alone suffices for selection.
The two high-covariance estimates then control the full high overlap. -/
theorem subset [DecidableEq τ] {n D : ℝ} {g : τ → ℝ} (hg : ∀ t,0 ≤ g t)
    (hn : 0 < n) (hd : 0 < D) (hΓ : n^3 ≤ ∑ t,g t) (hΓ' : ∑ t,g t ≤ 2*n^3)
    {A B C a b c : Matrix (ι × ι) τ ℂ} {P Q R G H : Mat ι}
    {U V W : Matrix ι ι ℂ} {u v w : Rows ι τ}
    (hA : Leg g n D A a (vectors U V u v) P)
    (hB : Leg g n D B b (vectors V W v w) Q)
    (hC : Leg g n D C c (vectors W U w u) R)
    (hG : Controlled g U V u v n D (348160*D/n) G)
    (hH : Controlled g V W v w n D (348160*D/n) H)
    (he : ‖block g A B C‖ ≤ Real.sqrt (n^3)) :
    ∃ J : Finset τ, 3*n^3/4 ≤ (∑ t ∈ J, g t) ∧
      let S := block g a b c
      let T := block (fun t => if t ∈ J then g t else 0) a b c
      (T*Sᴴ).trace.re ≤ ‖T‖ * (Real.sqrt (n^3) + 1800 * Real.sqrt (n*D)) +
        (800000*(n*D) + 500000000000*(Real.sqrt (D^5)/Real.sqrt (n^5))) := by
  let r (t : τ) := mass (R *ᵥ vectors W U w u t)
  let s := 32768*D/n^3
  have hr (t : τ) : 0 ≤ r t := GrowthWitness.mass_nonneg _
  have hs : 0 ≤ s := by unfold s; positivity
  have hm : ∑ t, g t * r t ≤ 8184*D := hC.cost.trans (by linarith only [hd])
  let J := univ.filter (fun t => r t ≤ s)
  refine ⟨J,GrowthRetain.threshold g r n D hg hr hn hΓ hm,?_⟩
  have hhighA := GrowthEnergy.one_leg hG J P r hg hΓ' hn hd hA.hp hA.unit hA.cap hr hm
  have hhighB := GrowthEnergy.one_leg hH J Q r hg hΓ' hn hd hB.hp hB.unit hB.cap hr hm
  have high := GrowthEnergy.combine
    (GrowthHigh.energy_nonneg _ _ _ _ _ hg (fun _ => Real.sqrt_nonneg _))
    (GrowthHigh.energy_nonneg _ _ _ _ _ hg (fun _ => Real.sqrt_nonneg _)) hs hhighA hhighB
  have hlow := low_residual hg (by positivity : 0 ≤ 8*n) P Q R
    hA.hp hA.hi hB.hp hB.hi hC.hp hC.hi
    hA.approxClip hA.exactClip hB.approxClip hB.exactClip hC.approxClip hC.exactClip
    hA.diff hB.diff hC.diff
  have ht (t : τ) : mass (R *ᵥ (fun i => c i t)) ≤ r t := by
    have hh := congrFun hC.cols t
    change (fun i => c i t) = _ at hh
    rw [hh]
  have h := GrowthSplit.split J g r s a b c P Q R hg hs hC.hp hC.hi ht
    (fun t h => (mem_filter.mp h).2)
  dsimp only at h
  rw [hA.cols,hB.cols] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hlow.trans (add_le_add he (residual_scale hn hd))) (norm_nonneg _)) high)

/-- The good subsum, selected after simultaneous clipping, satisfies
both inequalities needed for the scalar lower bound. -/
theorem good (ι τ : Type*) [Fintype ι] [DecidableEq ι] [Fintype τ] :
    GrowthFinish.Good ι τ := by
  classical
  intro A B C g hg ha hb hc hid R hr hn hd hsmall
  let n : ℝ := Fintype.card ι
  let D := (∑ t, g t) - n^3
  have hΓ : n^3 ≤ ∑ t,g t := sub_nonneg.mp hd.le
  have hΓ' : ∑ t,g t ≤ 2*n^3 := by
    change (∑ t,g t) - n^3 ≤ n^3/65536 at hsmall
    linarith only [hsmall,show 0 ≤ n^3 from (pow_nonneg hn.le 3)]
  obtain ⟨u,v,w,U,V,W,G,H,_,hu,hv,hw,heA,heB,heC,hU,hV,hW,hG,hH,_⟩ :=
    GrowthCyclic.simultaneous A B C g hg ha hb hc hid hn hd
  have hid' := cycleId A B C g hid
  have hid'' := cycleId B C A g hid'
  obtain ⟨P,hP⟩ := prepare A B C g hg ha hb hc hid u v hu hv heA U V hU hV
  obtain ⟨Q,hQ⟩ := prepare B C A g hg hb hc ha hid' v w hv hw heB V W hV hW
  obtain ⟨S,hS⟩ := prepare C A B g hg hc ha hb hid'' w u hw hu heC W U hW hU
  have hN := exact_norm A B C g hg hid U V W (n/256) hU hV hW
  obtain ⟨J,hJ,hbound⟩ := subset hg hn hd hΓ hΓ' hP hQ hS hG hH hN
  have hrank := GrowthRetain.rank_bound A B C g hg ha hb hc hid u v w hu hv hw heA heB heC
    U V W hU hV hW J hJ R hr hsmall
  have hgood := good_overlap (fun t => u t * U) (fun t => v t * V) (fun t => w t * W) g hg J
  obtain ⟨hnorm,hover⟩ := hgood
  dsimp only at hbound
  rw [arm_project u v U V hU.1,arm_project v w V W hV.1,arm_project w u W U hW.1] at hbound
  rw [hnorm] at hrank
  exact ⟨_,norm_nonneg _,hrank,hover.trans hbound⟩

#print axioms subset
#print axioms good
end
end GrowthAssembly
