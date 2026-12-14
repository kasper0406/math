import SmithRootShear
import SmithRootPermute

/-! Exact single-copy price after splitting, and an exact square
identity before splitting, in equal characteristic two. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] [CharP K 2] (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hv : DenseLengths v)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

include hu hl in
theorem split_price (t : K) (ht : t^2 = (s:K)) :
    treePrice v own (funVal (s:K)) u l = treePrice v own (funVal (0:K)) u l := by
  have hh : v t ≤ 1 := by
    have hk : v (t^2) ≤ 1 := ht ▸ s.property
    rw [map_pow] at hk
    exact le_of_not_gt fun h => hk.not_gt (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0))
  rw [← ht,← leaf_iso v _ _ _ (split_self t) (split_bounded v t hh)
    (split_bounded v t hh) u l hu hl,split_val]

include hv hu hl in
theorem square_price :
    treePrice v own (physicalProduct (funVal (s:K)) (funVal (s:K))) u l =
      treePrice v own (funVal (s:K)) u l + treePrice v own (funVal (0:K)) u l := by
  rw [← leaf_iso v _ _ _ (shear_self (s:K)) (shear_bounded v _ s.property)
    (shear_bounded v _ s.property) u l hu hl,shear_val,
    tree.swap_price v own _ _ u l hu hl,W_add v _ u l hu hl hv,add_comm]

include hv hu hl in
theorem exact_square (hs : ∀ t : Residue v, t^2 ≠ residue v s) {r : ℝ}
    (h : Fit (fun i => l / u i) r) :
    treePrice v own (physicalProduct (funVal (s:K)) (funVal (s:K))) u l =
      ↑((∑ i, u i * Real.log 2) + l * objective (fun i => l / u i) r) := by
  rw [square_price v s hv u l hu hl,single_price v s hs u l hu hl,W_price v u l hv h,
    WithBot.coe_add]

variable {B : Type} [Field B] (w : Valuation B ℝ≥0) (φ : K →+* B)
    (hφ : ∀ x, w (φ x) = v x)

theorem target_char (φ : K →+* B) : CharP B 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [← map_natCast φ,CharP.cast_eq_zero K 2,map_zero]

include hv hu hl hφ in
theorem exact_extension {r : ℝ} (h : Fit (fun i => l / u i) r) (t : B) (ht : t^2 = φ (s:K)) :
    treePrice w own (fun x => φ (funVal (s:K) x)) u l =
      ↑(l * objective (fun i => l / u i) r) := by
  let : CharP B 2 := target_char φ
  rw [map_value]
  exact (split_price w (mapRing v w φ hφ s) u l hu hl t ht).trans
    (W_price w u l (dense_map v w φ hφ hv) h)

include hv hu hl hφ in
theorem exact_closed [IsAlgClosed B] {r : ℝ} (h : Fit (fun i => l / u i) r) :
    treePrice w own (fun x => φ (funVal (s:K) x)) u l =
      ↑(l * objective (fun i => l / u i) r) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (φ (s:K)) (by decide : 0 < (2:ℕ))
  exact exact_extension v s hv u l hu hl w φ hφ h t ht

#print axioms split_price
#print axioms square_price
#print axioms exact_square
#print axioms exact_extension
#print axioms exact_closed
end
end SmithGauge.InseparableStar.Root
