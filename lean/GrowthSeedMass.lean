import GrowthSeedChirp

/-! Full Fourier tables identify the precise bias in the common
quadratic-mask model. The number of seeds is the group order. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {G H : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
  {χ : G → G → ℂ} {w : G → ℂ} {b : G →+ G}
  {a : ℝ} {X Y Z : G → Matrix H H ℂ}

theorem Chirp.mass (hc : Chirp χ w b) (hf : GrowthFusion.Frame χ)
    (d : G) (hd : a * ‖FourierSum χ w d‖ = 1) [Fintype ↥b.range] :
    (Fintype.card G * a)^2 = (Fintype.card ↥b.range:ℝ) := by
  classical
  have hn : FourierSum χ w d ≠ 0 := by intro hz; simp [hz] at hd
  have he (g : G) :
      (a * ‖FourierSum χ w (d+g)‖)^2 = if g ∈ b.range then (1:ℝ) else 0 := by
    by_cases h : g ∈ b.range
    · rw [ite_eq_left h]
      obtain ⟨t,rfl⟩ := h
      rw [hc.shift,hd,one_pow]
    · have h0 : FourierSum χ w (d+g) = 0 := by
        by_contra ht
        apply h
        simpa using (hc.support d hn (d+g)).mp ht
      simp [h,h0]
  have hs : ∑ g, ‖FourierSum χ w g‖^2 = (Fintype.card G:ℝ) * Fintype.card G := by
    have hu := GrowthFusion.square id w Function.injective_id hf.columns
    simpa only [GrowthFusion.eval,FourierSum,id_eq,mul_comm,hc.mask,one_pow,
      sum_const,card_univ,nsmul_eq_mul,one_mul,mul_one] using hu
  calc
    _ = ∑ g, (a * ‖FourierSum χ w g‖)^2 := by
      simp only [mul_pow,← mul_sum,hs]
      ring
    _ = ∑ g, (a * ‖FourierSum χ w (d+g)‖)^2 :=
      (Equiv.sum_comp (Equiv.addLeft d) (fun g => (a * ‖FourierSum χ w g‖)^2)).symm
    _ = _ := by
      simp only [he]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      congr 1
      exact (Fintype.card_subtype (fun g => g ∈ b.range)).symm

theorem Labels.quadratic (M : Labels X Y Z χ w) (h : GrowthCircuit.Uniform a X Y Z)
    (hc : Chirp χ w b) (hf : GrowthFusion.Frame χ) :
    (Fintype.card H:ℝ)^3 * (Fintype.card G * a)^2 ≤ Fintype.card G := by
  classical
  by_cases hn : Nonempty H
  · obtain ⟨i⟩ := hn
    have hd := M.profile h i i i i i i
    rw [ite_eq_left (by simp)] at hd
    rw [hc.mass hf _ hd]
    exact_mod_cast M.chirp h hc
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp

#print axioms Chirp.mass
#print axioms Labels.quadratic
end
end GrowthSeed
