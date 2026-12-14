import GrowthTripleProject

/-! Synthesize a Hermitian observable from the nested spans of all
strict superlevel sets. Every detected weight is below the
corresponding eigenvalue. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
local notation "M" => Matrix κ κ ℂ
local notation "V" => Matrix Unit κ ℂ
variable (u : τ → κ → ℂ)


def levels (w : τ → ℝ) (s : ℝ) := univ.filter (fun t => s < w t)

omit [DecidableEq τ] in
theorem level (w : τ → ℝ) (s : ℝ) (t : τ) : t ∈ levels w s ↔ s < w t := by simp [levels]

structure Observable (x w : τ → ℝ) (H : M) : Prop where
  hermitian : Hᴴ=H
  charge : H.trace.re = ∑ t, w t*x t
  support : ∀ Q : M, (∀ t, 0 < w t → Q *ᵥ u t = u t) → Q*H=H
  nonneg : ∀ (z : V) a, Wire H z a → z≠0 → 0 ≤ a
  detected : ∀ (z : V) a, Wire H z a → ∀ t, z*column (u t) ≠ 0 → w t ≤ a

omit [DecidableEq τ] in
theorem zero_observable (x : τ → ℝ) : Observable u x 0 0 := by
  have hh (z : V) (a : ℝ) (hz : Wire 0 z a) (hn : z ≠ 0) : 0 ≤ a := by
    unfold Wire at hz
    rw [Matrix.mul_zero] at hz
    exact (Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_right hn)).ge
  refine ⟨by simp,by simp,by intros; simp,hh,?_⟩
  intro z a hz t ht
  exact hh z a hz (fun h => ht (by rw [h,Matrix.zero_mul]))

omit [DecidableEq τ] in
theorem build (x w : τ → ℝ)
    (hn : ∀ t, 0 ≤ w t) (hx : ∀ s : ℝ, 0 ≤ s → ∑ t ∈ levels w s, x t = dim u (levels w s)) :
    ∃ H, Observable u x w H := by
  by_cases hu : (levels w 0).Nonempty
  · obtain ⟨i,hi,hl⟩ := exists_min_image (levels w 0) w hu
    let d := w i
    have hd : 0 < d := (level _ _ _).mp hi
    let v := fun t => if 0 < w t then w t - d else 0
    have hn' (t) : 0 ≤ v t := by
      unfold v
      split
      · exact sub_nonneg.mpr (hl t ((level _ _ _).mpr ‹_›))
      · exact le_rfl
    have hs (s : ℝ) (hs : 0 ≤ s) : levels v s = levels w (d+s) := by
      ext t
      rw [level,level]
      unfold v
      split <;> constructor <;> intro <;> linarith
    have hx' (s : ℝ) (h : 0 ≤ s) : ∑ t ∈ levels v s, x t = dim u (levels v s) := by
      rw [hs s h]
      exact hx _ (add_nonneg hd.le h)
    have hlt : (levels v 0).card < (levels w 0).card := by
      apply card_lt_card
      rw [hs 0 le_rfl,add_zero]
      exact ⟨fun t ht => (level _ _ t).mpr (hd.trans ((level _ _ t).mp ht)),
        fun h => (lt_irrefl d) ((level _ _ _).mp (h hi))⟩
    obtain ⟨H,hH⟩ := build x v hn' hx'
    obtain ⟨P,hP,hp,ht,hu',hq⟩ := projector u (levels w 0)
    have hph : P*H=H := by
      apply hH.support P
      intro t h
      by_cases hw : 0 < w t
      · exact hu' t ((level _ _ _).mpr hw)
      simp [v,hw] at h
    have hhp : H*P=H := by simpa only [conjTranspose_mul,hP,hH.hermitian] using congrArg Matrix.conjTranspose hph
    refine ⟨(d:ℂ) • P + H,?_⟩
    have ha (z : V) a (hz : Wire ((d:ℂ) • P+H) z a) (hne : z ≠ 0) : 0 ≤ a := by
      obtain ⟨hm,hz'⟩ := step P H hp hph hhp z hz
      by_cases h : z*P=0
      · exact (hz' h hne).ge
      exact hd.le.trans (sub_nonneg.mp (hH.nonneg _ _ hm h))
    refine ⟨?_,?_,?_,ha,?_⟩
    · simp [conjTranspose_smul,hP,hH.hermitian ]
    · rw [trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ht,
        hH.charge,← hx 0 le_rfl,levels,sum_filter,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun t _ => by
        by_cases h : 0 < w t
        · rw [ite_eq_left h,show v t = w t - d from ite_eq_left h]
          ring
        simp [v,le_antisymm (le_of_not_gt h) (hn t)]
    · intro Q hQ
      rw [Matrix.mul_add,Matrix.mul_smul,hq Q (fun t h => hQ t ((level _ _ _).mp h))]
      congr 1
      rw [← hph,← Matrix.mul_assoc,hq Q (fun t h => hQ t ((level _ _ _).mp h))]
    · intro z a hz t hne
      by_cases hw : 0 < w t
      · have ht' := (step P H hp hph hhp z hz).1
        have hne' : z*P*column (u t) ≠ 0 := by
          rw [detect P z (u t) (hu' t ((level _ _ _).mpr hw))]
          exact hne
        have hm := hH.detected _ _ ht' t hne'
        rw [show v t = w t-d from ite_eq_left hw] at hm
        linarith only [hm]
      exact (le_of_not_gt hw).trans (ha z a hz (fun h => hne (by rw [h,Matrix.zero_mul])))
  · have he : w=0 := by
      funext t
      exact le_antisymm (le_of_not_gt fun h => hu ⟨t,(level _ _ _).mpr h⟩) (hn t)
    rw [he]
    exact ⟨_,zero_observable u x⟩
termination_by (levels w 0).card

#print axioms build
end
end GrowthTriple
