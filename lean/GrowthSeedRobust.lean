import GrowthSeed

/-! A strict correlation gap suffices for packing. The protocol may be
approximated by the common quadratic form in mean over the seed. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {H G : Type} [Fintype H] [DecidableEq H] [AddCommGroup G] [Fintype G]
  {χ : G → G → ℂ} {w : G → ℂ} {b : G →+ G}

/-- Strict separation between the spectral magnitudes at matches and
mismatches. Off-target sums may have nonzero magnitude. -/
def Gap (χ : G → G → ℂ) (w : G → ℂ) (x y z : H → H → G)
    (r e : ℝ) : Prop :=
  ∀ i j k l m o,
    (i=l ∧ j=m ∧ k=o → r ≤ ‖FourierSum χ w (x i m + y j o + z k l)‖) ∧
    (¬(i=l ∧ j=m ∧ k=o) → ‖FourierSum χ w (x i m + y j o + z k l)‖ ≤ e)

variable {r e : ℝ} {x y z : H → H → G}

omit [Fintype H] in
theorem Gap.coset [Nonempty H] (hg : Gap χ w x y z r e) (hr : e < r) (he : 0 ≤ e)
    (hc : Chirp χ w b) :
    ∃ d : G, r ≤ ‖FourierSum χ w d‖ ∧
      ∀ i j k l m o, x i m + y j o + z k l - d ∈ b.range ↔ i=l ∧ j=m ∧ k=o := by
  obtain ⟨a⟩ := ‹Nonempty H›
  let d := x a a + y a a + z a a
  have hd : r ≤ ‖FourierSum χ w d‖ := (hg a a a a a a).1 ⟨rfl,rfl,rfl⟩
  have hn := lt_of_le_of_lt he hr
  have hz : FourierSum χ w d ≠ 0 := norm_pos_iff.mp (hn.trans_le hd)
  refine ⟨d,hd,?_⟩
  intro i j k l m o
  constructor
  · rintro ⟨t,ht⟩
    by_contra hf
    have hu := (hg i j k l m o).2 hf
    have hh : x i m + y j o + z k l = d+b t := by rw [ht,add_sub_cancel]
    rw [hh,hc.shift] at hu
    exact (not_le_of_gt hr) (hd.trans hu)
  · intro hm
    exact (hc.support d hz _).mp (norm_pos_iff.mp (hn.trans_le ((hg i j k l m o).1 hm)))

theorem Gap.pack [Nonempty H] (hg : Gap χ w x y z r e) (hr : e < r) (he : 0 ≤ e)
    (hc : Chirp χ w b) [Fintype ↥b.range] :
    (Fintype.card H)^3 * Fintype.card ↥b.range ≤ Fintype.card G := by
  obtain ⟨d,_,ht⟩ := hg.coset hr he hc
  exact affine_pack x y z d b.range ht

variable {a : ℝ} {X Y Z : G → Matrix H H ℂ}

def Near (X Y Z : G → Matrix H H ℂ) (χ : G → G → ℂ) (w : G → ℂ) (x y z : H → H → G)
    (ε : ℝ) : Prop :=
  ∀ i j k l m o, ∃ d : ℂ, ‖d‖ = 1 ∧
    ∑ s, ‖X s i m * (Y s j o * Z s k l) - d * (w s * χ (x i m + y j o + z k l) s)‖ ≤
      Fintype.card G * ε

omit [Fintype H] in
theorem Near.gap {ε : ℝ} (hn : Near X Y Z χ w x y z ε)
    (h : GrowthCircuit.Uniform a X Y Z) :
    Gap χ w x y z (a⁻¹-Fintype.card G*ε) (Fintype.card G*ε) := by
  intro i j k l m o
  let f s := X s i m * (Y s j o * Z s k l)
  let t s := w s * χ (x i m + y j o + z k l) s
  obtain ⟨d,hd,he⟩ := hn i j k l m o
  have hu : |‖∑ s, f s‖ - ‖FourierSum χ w (x i m + y j o + z k l)‖| ≤
      Fintype.card G*ε := by
    have hh := (abs_norm_sub_norm_le (∑ s, f s) (∑ s, d * t s)).trans
      (by rw [← sum_sub_distrib]; exact (norm_sum_le _ _).trans he :
        ‖(∑ s, f s)-(∑ s, d*t s)‖ ≤ Fintype.card G*ε)
    rwa [← mul_sum,norm_mul,hd,one_mul] at hh
  have hs : a * ‖∑ s, f s‖ = if i=l ∧ j=m ∧ k=o then 1 else 0 := by
    simpa only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1.le,apply_ite norm,
      norm_one,norm_zero] using congrArg norm (h.game i j k l m o)
  constructor
  · intro hm
    rw [ite_eq_left hm] at hs
    have hh : ‖∑ s, f s‖ = a⁻¹ := by rw [← one_div,eq_div_iff h.1.ne',mul_comm,hs]
    rw [hh] at hu
    linarith [(abs_le.mp hu).2]
  · intro hm
    rw [ite_eq_right hm] at hs
    rw [(mul_eq_zero.mp hs).resolve_left h.1.ne'] at hu
    linarith [(abs_le.mp hu).1]

local notation "S" => (Fintype.card G:ℝ)

omit [Fintype H] in
theorem Near.band {ε : ℝ} (hn : Near X Y Z χ w x y z ε)
    (h : GrowthCircuit.Uniform a X Y Z) (i : H) :
    |a⁻¹ - ‖FourierSum χ w (x i i + y i i + z i i)‖| ≤ S * ε := by
  let f s := X s i i * (Y s i i * Z s i i)
  let t s := w s * χ (x i i + y i i + z i i) s
  obtain ⟨d,hd,he⟩ := hn i i i i i i
  have hh := (abs_norm_sub_norm_le (∑ s, f s) (∑ s, d * t s)).trans
    (by rw [← sum_sub_distrib]; exact (norm_sum_le _ _).trans he :
      ‖(∑ s, f s)-(∑ s, d*t s)‖ ≤ S*ε)
  have hs : a * ‖∑ s, f s‖ = 1 := by
    simpa [f,Real.norm_of_nonneg h.1.le,abs_of_pos h.1] using congrArg norm (h.game i i i i i i)
  have hv : ‖∑ s, f s‖ = a⁻¹ := by rw [← one_div,eq_div_iff h.1.ne',mul_comm,hs]
  rwa [hv,← mul_sum,norm_mul,hd,one_mul] at hh

/-- No assumption of exact character dependence. If the mean discrepancy
is below half the protocol bias, then the original protocol pays both
the cubic seed lower bound and the stated bias-sensitive price. -/
theorem Near.robust [Nonempty H] [DecidableEq G] {ε : ℝ}
    (hn : Near X Y Z χ w x y z ε) (h : GrowthCircuit.Uniform a X Y Z)
    (hc : Chirp χ w b) (hf : GrowthFusion.Frame χ)
    (he : 0 ≤ ε) (hb : 2*ε < (S*a)⁻¹) :
    (Fintype.card H)^3 ≤ Fintype.card G ∧
    (Fintype.card H:ℝ)^3 ≤ S * ((S*a)⁻¹ + ε)^2 := by
  classical
  have hs : 0 < S := by positivity
  have hh : S * (S*a)⁻¹ = a⁻¹ := by
    have := h.1
    field_simp
  have hl : S*ε < a⁻¹-S*ε := by
    have hv := mul_lt_mul_of_pos_left hb hs
    rw [hh] at hv
    linarith
  have hp := (hn.gap h).pack hl (by positivity) hc
  refine ⟨le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hp,?_⟩
  obtain ⟨i⟩ := ‹Nonempty H›
  let d := x i i + y i i + z i i
  let t := ‖FourierSum χ w d‖
  have ht : |a⁻¹-t| ≤ S*ε := hn.band h i
  have ht0 : 0 < t := by linarith [(abs_le.mp ht).2,mul_nonneg hs.le he]
  have htu : t ≤ S * ((S*a)⁻¹+ε) := by
    rw [mul_add,hh]
    linarith [(abs_le.mp ht).1]
  have hm : (S * t⁻¹)^2 = (Fintype.card ↥b.range:ℝ) :=
    hc.mass hf d (inv_mul_cancel₀ ht0.ne')
  have hp' : (Fintype.card H:ℝ)^3 * (Fintype.card ↥b.range:ℝ) ≤ S := by exact_mod_cast hp
  rw [← hm] at hp'
  have ha := h.1
  apply le_of_mul_le_mul_right _ (show 0 < (S*t⁻¹)^2 by positivity)
  refine hp'.trans ?_
  rw [mul_assoc,← mul_pow]
  apply le_mul_of_one_le_right hs.le
  apply one_le_pow₀
  rw [← mul_assoc,mul_comm _ (S:ℝ),← div_eq_mul_inv]
  exact (one_le_div ht0).mpr htu

#print axioms Near.robust
#print axioms Near.gap
#print axioms Gap.pack
end
end GrowthSeed
