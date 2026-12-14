import GrowthRouteMixedProbe

/-! Digit and phase identities at the disjoint matchings. All digits,
including the four interpolation corrections, have a common radix. -/
namespace GrowthRoute.Mixed
open Matrix Finset GrowthShared
open GrowthRoute.Digits (Coord Free radix encode encode_inj digit read_digit filler filler_sq rot rot_apply rot_le)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {q d b : ℕ} [NeZero d] [NeZero b]

def pt (c : Coord q) (a x y u : Free q d) : Direct.Pts (q+1+4) (4*b) :=
  (jword c a x y, iword c a x y u, kword c a x y u)

variable (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)

include hb in
theorem freq_main (c : Coord q) (a x y u : Free q d) (l : Coord q) :
    Direct.freq (lab (b:=b) c a) (pt c a x y u) (l.castAdd 4) = v x y l := by
  simp only [Direct.freq,pt,j_read hb,i_read hb,k_read hb,lab_read hb]
  ring

theorem j_aux (c : Coord q) (a x y : Free q d) (i : Fin 4) :
    (((jword (b:=b) c a x y) (i.natAdd (q+1))).val : ℤ) = root (b:=b) c a x y i := by
  rw [jword,Fin.append_right]
  unfold root
  exact read_digit _ (by omega)

theorem k_aux (c : Coord q) (a x y u : Free q d) (i : Fin 4) :
    (((kword (b:=b) c a x y u) (i.natAdd (q+1))).val : ℤ) = 2*root (b:=b) c a x y i := by
  rw [kword,Fin.append_right]
  unfold root
  exact read_digit _ (by omega)

omit [NeZero d] in
theorem lab_aux (c : Coord q) (a : Free q d) (i : Fin 4) :
    (((lab (b:=b) c a) (i.natAdd (q+1))).val : ℤ) = 0 := by
  simp [lab]

theorem freq_aux (c : Coord q) (a x y u : Free q d) (i : Fin 4) :
    Direct.freq (lab (b:=b) c a) (pt c a x y u) (i.natAdd (q+1)) = 0 := by
  simp only [Direct.freq,pt,j_aux,k_aux,lab_aux,iword,Fin.append_right,Fin.val_zero,Int.natCast_zero]
  ring

include hb in
theorem cancel (c : Coord q) (a x y : Free q d) (hy : y ∈ fullMask c x) (u : Free q d) :
    Direct.degree (lab (b:=b) c a) (pt c a x y u) = 0 := by
  have hx : 0 ≤ -charge c a x y ∧ -charge c a x y < (2*(b:ℤ))^2 := by
    rcases mem_insert.mp hy with rfl | hy'
    · simp [charge,v]
      have := NeZero.pos b
      positivity
    · exact charge_bound hb c a x y hy'
  rw [Direct.degree,Fin.sum_univ_add]
  simp only [freq_main hb,freq_aux,mul_zero,add_zero]
  simp only [pt,j_read hb,lab_read hb,j_aux,lab_aux,add_sub_cancel_left,sub_zero]
  change charge c a x y + ∑ i, root (b:=b) c a x y i ^ 2 = 0
  rw [show ∑ i, root (b:=b) c a x y i ^ 2 = -charge c a x y from
    filler_sq _ hx,add_neg_cancel]

abbrev Phase (q : ℕ) := Fin (q+1+4) → ℂ

def main (z : Phase q) : Coord q → ℂ := fun l => z (l.castAdd 4)

include hb in
theorem coeff_test (c : Coord q) (a x y : Free q d) (hy : y ∈ fullMask c x)
    (u : Free q d) (z : Phase q) (hz : ∀ l, ‖main z l‖ = 1) (s : ℂ) :
    Direct.coeff z s (lab (b:=b) c a) (pt c a x y u) =
      Direct.phase (main z) (encode x) * star (Direct.phase (main z) (encode y)) := by
  rw [Direct.coeff,cancel hb c a x y hy,zpow_zero,mul_one,Fin.prod_univ_add]
  simp only [freq_main hb,freq_aux,zpow_zero,prod_const_one,mul_one]
  rw [show star (Direct.phase (main z) (encode y)) = (Direct.phase (main z) (encode y))⁻¹
        from (Complex.inv_eq_conj (Direct.phase_unit _ hz _)).symm,
    ← div_eq_mul_inv,Direct.phase,Direct.phase,← prod_div_distrib]
  refine prod_congr rfl fun l _ => ?_
  have h0 : main z l ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  change main z l ^ v x y l = _
  rw [v,zpow_sub₀ h0,zpow_natCast,zpow_natCast]

end
end GrowthRoute.Mixed
