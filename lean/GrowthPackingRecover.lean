import GrowthPackingSpacing

/-! Reconstruction after arbitrary sparse linear combinations of nodes. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

def response (S : Finset ℕ) (b : ℕ → 𝕜) (i : ℕ) : 𝕜 :=
  eval (i:𝕜) (Lagrange.interpolate S (fun x => (x:𝕜)) b)

theorem recover (b : ℕ → 𝕜) (hk : k ∈ H) (hu : Disjoint H D)
    (ht : Disjoint T D) (hc : H.card = T.card) (hb : ∀ j ∈ D, b j = 0) :
    b k = ∑ i ∈ T, response (H ∪ D) b i * eval (k:𝕜) (cardPoly 𝕜 (T ∪ D) i) := by
  let v : ℕ → 𝕜 := fun x => x
  let P := Lagrange.interpolate (H ∪ D) v b
  have hd : P.degree < ↑(T ∪ D).card := by
    rw [card_union_of_disjoint ht,← hc,← card_union_of_disjoint hu]
    exact Lagrange.degree_interpolate_lt b Nat.cast_injective.injOn
  have he (j) (hj : j ∈ H ∪ D) : eval (j:𝕜) P = b j :=
    Lagrange.eval_interpolate_at_node b Nat.cast_injective.injOn hj
  have hs := congrArg (eval (k:𝕜)) (Lagrange.eq_interpolate (v:=v) Nat.cast_injective.injOn hd)
  rw [he k (mem_union_left _ hk),Lagrange.interpolate_apply,eval_finsetSum,sum_union ht] at hs
  simp only [eval_mul,eval_C] at hs
  rw [sum_eq_zero (s:=D) (fun j hj => by rw [he j (mem_union_right _ hj),hb j hj,zero_mul]),
    add_zero] at hs
  exact hs

theorem enlarged (𝕜 : Type*) [RCLike 𝕜] (hk : k ∈ H) (hu : Disjoint H D) (i : ℕ) :
    ‖eval (i:𝕜) (cardPoly 𝕜 (H ∪ D) k)‖ = ‖eval (i:𝕜) (cardPoly 𝕜 H k)‖ *
      ((↑(∏ j ∈ D, sep i j):ℝ) / ↑(∏ j ∈ D, sep k j)) := by
  have hn := disjoint_left.mp hu hk
  rw [magnitude,magnitude,erase_union_distrib,erase_eq_of_notMem hn,
    prod_union (hu.mono_left (erase_subset _ _)),prod_union (hu.mono_left (erase_subset _ _)),
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

theorem cancel (𝕜 : Type*) [RCLike 𝕜] (hk : k ∈ H) (hi : i ∈ T)
    (hu : Disjoint H D) (ht : Disjoint T D) :
    ‖eval (i:𝕜) (cardPoly 𝕜 (H ∪ D) k)‖ * ‖eval (k:𝕜) (cardPoly 𝕜 (T ∪ D) i)‖ =
    ‖eval (i:𝕜) (cardPoly 𝕜 H k)‖ * ‖eval (k:𝕜) (cardPoly 𝕜 T i)‖ := by
  have hn (a) (ha : a ∉ D) : (↑(∏ j ∈ D, sep a j):ℝ) ≠ 0 := by
    have hh : 0 < ∏ j ∈ D, sep a j := by
      refine Finset.prod_pos fun j hj => ?_
      have : a ≠ j := by rintro rfl; contradiction
      unfold sep
      omega
    exact_mod_cast hh.ne'
  rw [enlarged 𝕜 hk hu,enlarged 𝕜 hi ht,mul_mul_mul_comm,
    div_mul_div_cancel₀ (hn k (disjoint_left.mp hu hk)),div_self (hn i (disjoint_left.mp ht hi)),
    mul_one]

#print axioms recover
#print axioms cancel
end
end GrowthPacking
