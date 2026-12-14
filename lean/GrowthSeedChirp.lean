import GrowthSeedAffine

/-! Quadratic phases in the seed. A fixed quadratic mask is allowed,
while all three linear labels are arbitrary functions of their input pairs. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {G A H : Type} [AddCommGroup G] [AddCommGroup A] [Fintype G] [Fintype A]
  [Fintype H] [DecidableEq H]

structure Chirp (χ : G → A → ℂ) (w : A → ℂ) (b : A →+ G) : Prop where
  mask : ∀ s, ‖w s‖ = 1
  unit : ∀ g s, ‖χ g s‖ = 1
  first : ∀ g h s, χ (g+h) s = χ g s * χ h s
  second : ∀ g s t, χ g (s+t) = χ g s * χ g t
  orth : ∀ g h, g ≠ h → ∑ s, χ g s * (starRingEnd ℂ) (χ h s) = 0
  diff : ∀ t, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ s, w (s+t) = d * (w s * χ (b t) s)

variable {χ : G → A → ℂ} {w : A → ℂ} {b : A →+ G}

omit [Fintype G] in
theorem Chirp.shift (h : Chirp χ w b) (g : G) (t : A) :
    ‖FourierSum χ w (g + b t)‖ = ‖FourierSum χ w g‖ := by
  obtain ⟨d,hd,hs⟩ := h.diff t
  have he : FourierSum χ w g = (d * χ g t) * FourierSum χ w (g + b t) := by
    unfold FourierSum
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun s => w s * χ g s),mul_sum]
    refine sum_congr rfl fun s _ => ?_
    change w (s+t) * χ g (s+t) = _
    rw [hs,h.second,h.first]
    ring
  exact (by rw [he,norm_mul,norm_mul,hd,h.unit,one_mul,one_mul])

omit [Fintype G] in
theorem Chirp.orth_pair (h : Chirp χ w b) (g z : G) (t : A)
    (hne : g + b t ≠ z) :
    ∑ s, (w (s+t) * χ g (s+t)) * (starRingEnd ℂ) (w s * χ z s) = 0 := by
  obtain ⟨d,_,hs⟩ := h.diff t
  calc
    _ = (d * χ g t) * ∑ s, χ (g + b t) s * (starRingEnd ℂ) (χ z s) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hw : w s * (starRingEnd ℂ) (w s) = 1 := by
        rw [RCLike.mul_conj,h.mask]
        simp
      rw [hs,h.second,h.first,map_mul]
      linear_combination
        d * χ g t * χ g s * χ (b t) s * (starRingEnd ℂ) (χ z s) * hw
    _ = _ := by rw [h.orth _ _ hne,mul_zero]

omit [Fintype G] in
theorem Chirp.support (h : Chirp χ w b) (g : G) (hg : FourierSum χ w g ≠ 0) (z : G) :
    FourierSum χ w z ≠ 0 ↔ z - g ∈ b.range := by
  constructor
  · intro hz
    by_contra hn
    have hh (t) : g + b t ≠ z := by
      intro he
      apply hn
      refine ⟨t,?_⟩
      rw [← he,add_sub_cancel_left]
    have he : FourierSum χ w g * (starRingEnd ℂ) (FourierSum χ w z) = 0 := by
      calc
        _ = ∑ s, ∑ t, (w (s+t) * χ g (s+t)) * (starRingEnd ℂ) (w s * χ z s) := by
          unfold FourierSum
          rw [map_sum,mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [← sum_mul]
          exact congrArg (fun y => y * (starRingEnd ℂ) (w s * χ z s))
            (Equiv.sum_comp (Equiv.addLeft s) (fun t => w t * χ g t)).symm
        _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun t _ => h.orth_pair _ _ t (hh t)
    exact mul_ne_zero hg ((map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hz) he
  · rintro ⟨t,ht⟩
    have hz : z = g + b t := by rw [ht,add_sub_cancel]
    exact norm_ne_zero_iff.mp (by rw [hz,h.shift]; exact norm_ne_zero_iff.mpr hg)

theorem Labels.chirp {a : ℝ} {X Y Z : A → Matrix H H ℂ} (M : Labels X Y Z χ w)
    (h : GrowthCircuit.Uniform a X Y Z) (hc : Chirp χ w b) [Fintype ↥b.range] :
    (Fintype.card H)^3 * Fintype.card ↥b.range ≤ Fintype.card G := by
  by_cases hn : Nonempty H
  · obtain ⟨i⟩ := hn
    let d := M.x i i + M.y i i + M.z i i
    have hd : FourierSum χ w d ≠ 0 := by
      have hh := M.profile h i i i i i i
      change a * ‖FourierSum χ w d‖ = _ at hh
      intro hz
      simp [hz] at hh
    refine M.affine h d b.range (fun g hg => (hc.support d hd g).mp ?_)
      (fun g => (hc.support d hd g).mpr)
    intro hg0
    simp [hg0] at hg
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp

#print axioms Chirp.support
#print axioms Labels.chirp
end
end GrowthSeed
