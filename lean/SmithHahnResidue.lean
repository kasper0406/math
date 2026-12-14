import SmithHahn

/-! A constant with no square root in the coefficient field still has
no square root in the residue field of this valuation. -/
namespace SmithGauge.Hahn
open HahnSeries
open scoped NNReal
noncomputable section

variable {F : Type} [Field F]
local notation "K" => HahnSeries ℝ F

local notation "v" => val F

theorem unit_val {a : F} (h : a ≠ 0) : v (single (0:ℝ) a) = 1 := by
  apply NNReal.eq
  change (size (single (0:ℝ) a) : ℝ) = _
  rw [size_ne _ (single_ne_zero h),order_single h,neg_zero,Real.exp_zero,NNReal.coe_one]

def lift (a : F) (h : a ≠ 0) : (val F).valuationSubring :=
  ⟨single (0:ℝ) a,(unit_val h).le⟩

theorem coeff_zero (x : (val F).valuationSubring) (h : IsLocalRing.residue _ x = 0) :
    (x : K).coeff 0 = 0 := by
  by_cases hx : (x : K) = 0
  · rw [hx]; rfl
  have hn : v (x:K) ≠ 1 := fun hh => ((SmithReduction.residue_ne_zero_iff v x).mpr hh) h
  have hu : v (x:K) < 1 := lt_of_le_of_ne x.property hn
  have hh := Real.log_neg (NNReal.coe_pos.mpr ((val F).pos_iff.mpr hx)) (NNReal.coe_lt_coe.mpr hu)
  rw [length _ hx] at hh
  exact coeff_eq_zero_of_lt_order (by linarith)

theorem nonsquare {a : F} (ha : a ≠ 0) (hn : ∀ b : F, b^2 ≠ a) :
    ∀ z : Residue v, z^2 ≠ InseparableStar.residue v (lift a ha) := by
  intro z hz
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective z
  have hu : IsLocalRing.residue _ x ≠ 0 := by
    intro he
    have hh := (SmithReduction.residue_ne_zero_iff v (lift a ha)).mpr (unit_val ha)
    apply hh
    rw [← show _ = IsLocalRing.residue _ (lift a ha) from hz,he,zero_pow (by decide : 2 ≠ 0)]
  have he := (SmithReduction.residue_ne_zero_iff v x).mp hu
  have hx : (x:K) ≠ 0 := by intro hh; rw [hh,map_zero] at he; exact zero_ne_one he
  have ho : (x:K).order = 0 := by
    have hl := length (x:K) hx
    rw [he,NNReal.coe_one,Real.log_one] at hl
    exact neg_eq_zero.mp hl.symm
  have hs : IsLocalRing.residue _ (x^2-lift a ha) = 0 := by
    rw [map_sub,map_pow,sub_eq_zero]; exact hz
  have hh := coeff_zero _ hs
  change ((x:K)^2-single (0:ℝ) a).coeff 0 = 0 at hh
  have hm := coeff_mul_order_add_order (x:K) (x:K)
  rw [leadingCoeff_eq,ho,zero_add] at hm
  rw [coeff_sub,sq,hm,coeff_single,ite_eq_left rfl,sub_eq_zero,← sq] at hh
  exact hn _ hh

theorem two [CharP F 2] : CharP (Residue v) 2 := by
  have he : ((2:ℕ):K) = 0 := by
    rw [← single_zero_natCast,CharP.cast_eq_zero F 2,map_zero]
  have hs : ((2:ℕ):(val F).valuationSubring) = 0 := by
    apply Subtype.ext
    exact he
  have hz : ((2:ℕ):Residue v) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (val F).valuationSubring),hs,map_zero]
  have h := (CharP.cast_eq_zero_iff (Residue v) (ringChar (Residue v)) 2).mp hz
  have ht := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left
    (CharP.char_ne_one (Residue v) (ringChar (Residue v)))
  exact ringChar.of_eq ht

#print axioms nonsquare
#print axioms two

end
end SmithGauge.Hahn
