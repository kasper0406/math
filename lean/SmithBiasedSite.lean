import SmithBiasedAxis
import SmithBiasedGrid

/-! Local Smith certificates for real-weighted families in arbitrary
residue characteristic. -/

namespace SmithGauge
open Price SmithMixed.Flag SmithMixed.Flag.Joint.Biased
open scoped NNReal
noncomputable section

variable {K L P Q : Type} [Field K] [Fintype L] [DecidableEq L]
    (v : Valuation K ℝ≥0)
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    {o l m : L} {k : ∀ i,Fin (r i) → ℕ}

theorem projected_site {g : ∀ i,Fin (r m) → Fin (r i)} (h : l ≠ m)
    (hg : Follows l m (siteChart r) (siteFamily v T) g) (hk : Separate l m g k)
    (hj : ∀ i, Function.Injective (k i)) (hp : ∀ i,0 < (p m).w i)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun i => joinLaw (p i) (q i)) :=
  site_product v (projected_product h hg hk hj hp (site_balanced v ht) (site_balanced v hu))

variable [Fintype P]

theorem slices_site (h : l ≠ m) (hk : ∀ i,Function.Injective (k i))
    (ht : Slices l m (siteChart r) (siteFamily v T) k p)
    (hq : ∀ i,0 < (q l).w i) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun i => joinLaw (p i) (q i)) :=
  site_product v (Joint.Biased.product h hk ht hq (site_balanced v hu))

theorem flat_site (h : l ≠ m) (hr : Bridge.rest l m = {o})
    (hf : Flat (unfoldLeg o (siteFamily v T)))
    (ho : ∀ i,0 < (p o).w i) (hp : ∀ i,0 < (p m).w i)
    (hq : ∀ i,0 < (q l).w i) (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun i => joinLaw (p i) (q i)) :=
  site_product v (flat_product h hr hf (site_balanced v ht) ho hp hq (site_balanced v hu))

#print axioms projected_site
#print axioms slices_site
#print axioms flat_site
end
end SmithGauge
