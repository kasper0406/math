import GrowthMaskCollision

/-! Spectral profiles may now be different on every input of the third player. -/
namespace GrowthMask
open Finset Matrix GrowthSeed
noncomputable section

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
    {x y z : H → H → G}

/-- A different score function is allowed at each pair of endpoints. -/
theorem Separates.profile (hs : Separates x y z) (f : H → H → G → ℝ)
    {r W : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ W)
    (hf : ∀ i j k, r ≤ f i k (triangle x y z i j k))
    (hm : ∀ i k, ∑ d, (f i k d)^2 ≤ W) :
    (Fintype.card H:ℝ)^3 * r^2 ≤ Fintype.card G * W := by
  classical
  by_cases hn : Nonempty H
  · have hb (i k : H) :
        ((Fintype.card H:ℝ)*r)^2 ≤
          (∑ h, ∑ j, if triangle x y z i j k = triangle x y z i h k then (1:ℝ) else 0)*W := by
      have hh := sum_le_sum (s:=univ) (fun j _ => hf i j k)
      rw [sum_const,card_univ,nsmul_eq_mul] at hh
      refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
      exact (multiplicity (fun j => triangle x y z i j k) (f i k)).trans
        (mul_le_mul_of_nonneg_left (hm i k) (by positivity))
    have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun k _ => hb i k
    simp only [sum_const,card_univ,nsmul_eq_mul,← sum_mul] at ht
    have hu := sum_le_sum (s:=univ) fun h _ => hs.anchor h
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
    have hv := ht.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_of_eq (sum_congr rfl fun i _ => sum_comm)) hu) hw)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
    convert hv using 1 <;> ring
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp only [Fintype.card_of_isEmpty,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),zero_mul]
  positivity

variable {χ : G → G → ℂ} {r e : ℝ}

/-- Two additive label systems and an arbitrary per-endpoint mask. -/
def PairGap (χ : G → G → ℂ) (w : H → H → G → ℂ) (x y : H → H → G)
    (r e : ℝ) : Prop :=
  ∀ i j k l m o,
    (i=l ∧ j=m ∧ k=o → r ≤ ‖FourierSum χ (w k l) (x i m + y j o)‖) ∧
    (¬(i=l ∧ j=m ∧ k=o) → ‖FourierSum χ (w k l) (x i m + y j o)‖ ≤ e)

omit [Fintype H] [AddCommGroup G] in
theorem parseval [DecidableEq G] (hf : GrowthFusion.Frame χ) (w : G → ℂ)
    (hw : ∀ s, ‖w s‖ = 1) :
    ∑ d, ‖FourierSum χ w d‖ ^2 = (Fintype.card G:ℝ)^2 := by
  have hu := GrowthFusion.square id w Function.injective_id hf.columns
  simpa only [GrowthFusion.eval,FourierSum,id_eq,mul_comm,hw,one_pow,
    sum_const,card_univ,nsmul_eq_mul,one_mul,mul_one,sq] using hu

theorem PairGap.bound [DecidableEq G] {w : H → H → G → ℂ} (hg : PairGap χ w x y r e)
    (hf : GrowthFusion.Frame χ) (hw : ∀ k l s, ‖w k l s‖ = 1) (hr : e < r) (he : 0 ≤ e) :
    (Fintype.card H:ℝ)^3 * r^2 ≤ (Fintype.card G:ℝ)^3 := by
  classical
  have hs : Separates x y (fun _ _ => 0) := by
    intro i j k l m o h hh
    by_contra ht
    have ha := (hg i m k l j o).2 (fun h => ht ⟨h.1,h.2.1.symm,h.2.2⟩)
    have hb := (hg l h k l h k).1 ⟨rfl,rfl,rfl⟩
    simp only [triangle,add_zero] at hh
    rw [hh] at ha
    exact (not_le_of_gt hr) (hb.trans ha)
  have hc := hs.profile (fun i k d => ‖FourierSum χ (w k i) d‖)
    (he.trans hr.le) (sq_nonneg (Fintype.card G:ℝ))
    (fun i j k => by simpa [triangle] using (hg i j k i j k).1 ⟨rfl,rfl,rfl⟩)
    (fun i k => (parseval hf _ (hw k i)).le)
  exact hc.trans_eq (by ring)

theorem any_mask [DecidableEq G] {w : G → ℂ} (hg : Gap χ w x y z r e)
    (hf : GrowthFusion.Frame χ) (hw : ∀ s, ‖w s‖ = 1) (hr : e < r) (he : 0 ≤ e) :
    (Fintype.card H:ℝ)^3 * r^2 ≤ (Fintype.card G:ℝ)^3 := by
  classical
  have hs : Separates x y z := by
    intro i j k l m o h hh
    by_contra ht
    have ha := (hg i m k l j o).2 (fun h => ht ⟨h.1,h.2.1.symm,h.2.2⟩)
    have hb := (hg l h k l h k).1 ⟨rfl,rfl,rfl⟩
    rw [hh] at ha
    exact (not_le_of_gt hr) (hb.trans ha)
  have hc := hs.min (fun d => ‖FourierSum χ w d‖) r (he.trans hr.le)
    (fun i j k => (hg i j k i j k).1 ⟨rfl,rfl,rfl⟩)
  rw [parseval hf _ hw] at hc
  exact hc.trans_eq (by ring)

#print axioms Separates.profile
#print axioms PairGap.bound
#print axioms any_mask
end
end GrowthMask
