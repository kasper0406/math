import SmithOverlapSaturation

/-! The three-arm price drops precisely on the extensions in which the
residue nonsquare splits. The conclusion compares full infima, including
all choices of presentation and all gauges. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K B : Type} [Field K] [Field B] (v : Valuation K ℝ≥0)
    (w : Valuation B ℝ≥0) (φ : K →+* B) (hφ : ∀ x, w (φ x) = v x)
    (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (a : L → ℝ) (ha : ∀ i, 0 < a i)

include hφ in
theorem dense_map (hv : DenseLengths v) : DenseLengths w := by
  intro t
  refine closure_mono ?_ (hv t)
  rintro _ ⟨x,rfl⟩
  exact ⟨Units.map φ.toMonoidHom x,congrArg (fun y : ℝ≥0 => Real.log (y : ℝ)) (hφ _)⟩

theorem map_value (φ : K →+* B) (c : K) :
    (fun x => φ (funVal c x)) = funVal (φ c) := by
  funext x
  simp [funVal,map_sum,apply_ite φ,amps]

variable [CharP (Residue v) 2]

include hφ in
theorem residue_char : CharP (Residue w) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  change ((2 : ℕ) : IsLocalRing.ResidueField w.valuationSubring) = 0
  rw [← map_natCast (IsLocalRing.residue w.valuationSubring),IsLocalRing.residue_eq_zero_iff,
    w.mem_maximalIdeal_iff]
  have hh : IsLocalRing.residue v.valuationSubring ((2 : ℕ) : v.valuationSubring) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (Residue v) _
  rw [IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff] at hh
  change w (w.valuationSubring.subtype ((2 : ℕ) : w.valuationSubring)) < 1
  change v (v.valuationSubring.subtype ((2 : ℕ) : v.valuationSubring)) < 1 at hh
  rw [map_natCast] at hh ⊢
  rw [← map_natCast φ,hφ]
  exact hh

include hs ha in
theorem drop_iff (hv : DenseLengths v) :
    treeInf w own a (fun x => φ (funVal (s : K) x)) < treeInf v own a (funVal (s : K)) ↔
      ∃ t : Residue w, t^2 = residue w (mapRing v w φ hφ s) := by
  let : CharP (Residue w) 2 := residue_char v w φ hφ
  let u := mapRing v w φ hφ s
  rw [map_value,single_inf v s hs a ha]
  change treeInf w own a (funVal (u : B)) < _ ↔ _
  rw [lt_iff_le_and_ne,and_iff_right (bound w u a ha),
    ne_eq,single_iff w u a (dense_map v w φ hφ hv) ha]
  push Not
  rfl

include hs ha hφ in
theorem drop_of_root (hv : DenseLengths v) (z : B) (hz : z^2 = φ (s : K)) :
    treeInf w own a (fun x => φ (funVal (s : K) x)) < treeInf v own a (funVal (s : K)) := by
  apply (drop_iff v w φ hφ s hs a ha hv).mpr
  have he : w z ≤ 1 := by
    have hu : w (z^2) ≤ 1 := hz ▸ (hφ _).trans_le s.property
    rw [map_pow] at hu
    exact le_of_not_gt fun h => hu.not_gt (one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0))
  let t : w.valuationSubring := ⟨z,he⟩
  have ht : t^2 = mapRing v w φ hφ s := Subtype.ext (by
    exact (map_pow w.valuationSubring.subtype t 2).trans hz)
  refine ⟨residue w t,?_⟩
  rw [← ht]
  exact (map_pow _ _ _).symm

include hs ha hφ in
theorem drop_closed [IsAlgClosed B] (hv : DenseLengths v) :
    treeInf w own a (fun x => φ (funVal (s : K) x)) < treeInf v own a (funVal (s : K)) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (φ (s : K)) (by decide : 0 < (2:ℕ))
  exact drop_of_root v w φ hφ s hs a ha hv z hz

#print axioms drop_iff
#print axioms drop_of_root
#print axioms drop_closed
end
end SmithGauge.InseparableStar
