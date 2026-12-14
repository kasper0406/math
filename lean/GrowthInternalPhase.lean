import GrowthInternalConcentration

/-! The kernel rank is insensitive to the interpolation variable, the
auxiliary digits and simultaneous phase rotation of all main digits.
Complex weights in a common phase class combine before counting. -/
namespace GrowthInternal
open Matrix Finset GrowthRoute
open GrowthRoute.Mixed (Phase main kernel)
open GrowthRoute.Digits (Coord Free encode encode_sum rot)
open scoped Classical
noncomputable section

variable {q d : ℕ} [NeZero d] {τ β : Type} [Fintype τ]

/-- Divide all main phases by the phase at the first digit. -/
def relative (z : Phase q) : Coord q → ℂ :=
  fun l => main z l / main z 0

def net (z : τ → Phase q) (g : τ → ℂ) (r : Coord q → ℂ) : ℂ :=
  ∑ t, if relative (z t) = r then g t else 0

def active (z : τ → Phase q) (g : τ → ℂ) : Finset (Coord q → ℂ) :=
  (univ.image (fun t => relative (z t))).filter fun r => net z g r ≠ 0

theorem active_card (z : τ → Phase q) (g : τ → ℂ) :
    (active z g).card ≤ Fintype.card τ :=
  (card_filter_le _ _).trans (card_image_le.trans (card_univ.le))

theorem group (z : τ → Phase q) (g : τ → ℂ) (f : (Coord q → ℂ) → ℂ) :
    ∑ r ∈ active z g, net z g r * f r = ∑ t, g t * f (relative (z t)) := by
  let S := univ.image (fun t => relative (z t))
  have hs (t) : relative (z t) ∈ S := mem_image_of_mem _ (mem_univ t)
  calc
    _ = ∑ r ∈ S, net z g r * f r := by
      rw [active,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      split
      · rfl
      · next h => simp [not_ne_iff.mp h]
    _ = _ := by
      simp only [net,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by simp only [sum_ite_eq,hs t,↓reduceIte]

theorem relative_phase (z : Phase q) (x : Free q d) :
    Direct.phase (relative z) (encode x) =
      Direct.phase (main z) (encode x) / main z 0 ^ (q*d) := by
  simp only [Direct.phase,relative,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,encode_sum]

theorem relative_pair (z : Phase q) (hz : ‖main z 0‖ = 1) (x y : Free q d) :
    Direct.phase (relative z) (encode x) * star (Direct.phase (relative z) (encode y)) =
    Direct.phase (main z) (encode x) * star (Direct.phase (main z) (encode y)) := by
  have hh : main z 0 ^ (q*d) * star (main z 0 ^ (q*d)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz]
    simp
  rw [relative_phase,relative_phase,star_div₀,div_mul_div_comm,hh,div_one]

/-- Only the surviving relative phases index the summands. -/
theorem kernel_group (z : τ → Phase q) (hz : ∀ t, ‖main (z t) 0‖ = 1)
    (g : τ → ℂ) (x y : Free q d) :
    kernel d z g x y = rot (∑ t, g t) *
      ∑ r ∈ active z g, net z g r *
        (Direct.phase r (encode x) * star (Direct.phase r (encode y))) := by
  rw [kernel,submatrix_apply,Direct.mix_entry,group z g
    (fun r => Direct.phase r (encode x) * star (Direct.phase r (encode y)))]
  simp only [relative_pair _ (hz _),Function.comp_apply]

/-- A rank bound by distinct main frequencies modulo common rotation,
after removing any classes of total complex weight zero. -/
theorem rank_active (z : τ → Phase q) (hz : ∀ t, ‖main (z t) 0‖ = 1) (g : τ → ℂ) :
    (kernel d z g).rank ≤ (active z g).card := by
  let S := active z g
  let A : Matrix (Free q d) S ℂ := Matrix.of fun x r =>
    rot (∑ t, g t) * net z g r * Direct.phase r (encode x)
  let B : Matrix S (Free q d) ℂ := Matrix.of fun r y => star (Direct.phase r (encode y))
  have he : kernel d z g = A * B := by
    ext x y
    rw [kernel_group z hz g,Matrix.mul_apply,← sum_coe_sort S]
    simp only [A,B,Matrix.of_apply,mul_sum,mul_assoc]
  rw [he]
  have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  simpa only [Fintype.card_coe,S] using hr

theorem rankAt_active (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (g : β → τ → ℂ) (i : β) :
    rankAt d z g i ≤ (active (z i) (g i)).card :=
  Nat.cast_le.mpr (rank_active (z i) (fun t => hz i t 0) (g i))

#print axioms rank_active
end
end GrowthInternal
