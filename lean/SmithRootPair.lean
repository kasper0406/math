import SmithRootExact

/-! The same integral shear adds one parameter to another. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem shear_pair (s t : K) :
    physicalMap (leaves (shear s)) (physicalProduct (funVal s) (funVal t)) =
      physicalProduct (funVal s) (funVal (s+t)) := by
  funext x
  rw [product_sparse,leaf_sparse]
  simp [form,amps,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ,physicalProduct,explicit]
  rcases hx : x (some 0) with ⟨i,a⟩
  rcases hy : x (some 1) with ⟨j,b⟩
  rcases hz : x (some 2) with ⟨k,c⟩
  have h3 : (3 : K) = 1 := by rw [show (3 : K) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [shear,SmithMixed.Flag.Inseparable.shift,direct]
  all_goals
    ring_nf
    simp [CharTwo.two_eq_zero,Matrix.one_apply]
  all_goals
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [CharTwo.two_eq_zero]
  all_goals rw [h3,mul_one]
  all_goals ring


variable (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hv : DenseLengths v)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

include hu hl in
theorem pair_price (t : K) :
    treePrice v own (physicalProduct (funVal (s:K)) (funVal t)) u l =
      treePrice v own (physicalProduct (funVal (s:K)) (funVal ((s:K)+t))) u l := by
  rw [← leaf_iso v _ _ _ (shear_self (s:K)) (shear_bounded v _ s.property)
    (shear_bounded v _ s.property) u l hu hl,shear_pair]

include hv hu hl in
theorem split_add (t : K) (ht : t^2 = (s:K)) {Q : V → Type} [∀ x,Fintype (Q x)]
    (H : (∀ x,Q x) → K) :
    treePrice v own (physicalProduct (funVal (s:K)) H) u l =
      treePrice v own (funVal (s:K)) u l + treePrice v own H u l := by
  have hh : v t ≤ 1 := by
    have hk : v (t^2) ≤ 1 := ht ▸ s.property
    rw [map_pow] at hk
    exact le_of_not_gt fun h => hk.not_gt (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0))
  let T := leaves (split t)
  have hi (x) : T x * T x = 1 := by cases x <;> simp [T,leaves,split_self]
  have hb : ∀ x i j, v (T x i j) ≤ 1 := leaf_bound v _ (split_bounded v t hh)
  rw [split_price v s u l hu hl t ht,← ht,← tree.ancilla_iso v own T _ H T hi hb hb u l hu hl]
  unfold T
  rw [split_val,W_add v _ u l hu hl hv]

include hv hu hl in
theorem linked_price (b : v.valuationSubring) (t : K) (ht : t^2 = (s:K)+(b:K)) :
    treePrice v own (physicalProduct (funVal (s:K)) (funVal (b:K))) u l =
      treePrice v own (funVal (s:K)) u l + treePrice v own (funVal (0:K)) u l := by
  rw [pair_price v s u l hu hl (b:K),tree.swap_price v own _ _ u l hu hl,
    show (s:K)+(b:K) = ((s+b : v.valuationSubring):K) from rfl,
    split_add v (s+b) hv u l hu hl t ht,split_price v (s+b) u l hu hl t ht,add_comm]

include hv hu hl in
theorem extend_add {B : Type} [Field B] (w : Valuation B ℝ≥0) (φ : K →+* B)
    (hφ : ∀ x, w (φ x) = v x) (t : B) (ht : t^2 = φ (s:K))
    {Q : V → Type} [∀ x,Fintype (Q x)] (H : (∀ x,Q x) → B) :
    treePrice w own (physicalProduct (fun x => φ (funVal (s:K) x)) H) u l =
      treePrice w own (fun x => φ (funVal (s:K) x)) u l + treePrice w own H u l := by
  let : CharP B 2 := target_char φ
  rw [map_value]
  exact split_add w (mapRing v w φ hφ s) (dense_map v w φ hφ hv) u l hu hl t ht H

#print axioms linked_price
#print axioms extend_add
#print axioms shear_pair
#print axioms pair_price
#print axioms split_add
end
end SmithGauge.InseparableStar.Root
