import GrowthPackingRate

/-! The same test with one unrestricted group costs at most w. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

def selector (𝕜 : Type*) [RCLike 𝕜] (w : ℕ) (_ : Unit) (t : ↥(targets w)) (i : ℕ) : 𝕜 :=
  if t.val = i then 1 else 0

def middle (𝕜 : Type*) [RCLike 𝕜] (w : ℕ) (g : Unit) (t : ↥(targets w))
    (i : ℕ) (j : Fin w) : 𝕜 := if j.val = 1 then selector 𝕜 w g t i else 0

theorem all_group (𝕜 : Type*) [RCLike 𝕜] (hw : w = d+2) :
    Groups w d w (fun (_ : Unit) (_ : ℕ) => (1:𝕜)) := by
  refine ⟨le_rfl,fun _ _ => by simp,fun _ =>
    ⟨rest w d,Subset.rfl,?_,fun j hj hn => (hn hj).elim⟩⟩
  have he : 0 ∉ nodes w d := by simp [nodes]
  rw [rest,card_insert_of_notMem he,nodes,Nat.card_Ioc]
  omega

theorem dense (hw : 1 < w) (R : ℕ → ℕ → 𝕜[X]) (g : Unit) (hi : i ∈ targets w) (d : ℕ) :
    ∑ t, selector 𝕜 w g t i * slope (middle 𝕜 w g t i) * selector 𝕜 w g t i =
      ∑ k ∈ grid w d, (1:𝕜) * (cleared w d i k (R i k)).coeff 1 := by
  simp only [one_mul,signed hi]
  rw [sum_eq_single (⟨i,hi⟩ : ↥(targets w))]
  · rw [slope,sum_eq_single (⟨1,hw⟩ : Fin w)]
    · simp [selector,middle]
    · intro j _ hj
      have h : j.val ≠ 1 := fun hh => hj (Fin.ext hh)
      simp [middle,h]
    simp
  · intro j _ hj
    have h : j.val ≠ i := fun hh => hj (Subtype.ext hh)
    simp [selector,h]
  simp

theorem dense_price (𝕜 : Type*) [RCLike 𝕜] (hw : 1 < w) :
    pooledPrice (selector 𝕜 w) (middle 𝕜 w) (selector 𝕜 w) = w := by
  have ha (t : ↥(targets w)) : outer w (selector 𝕜 w () t) = 1 := by
    unfold outer
    rw [sum_eq_single t.val]
    · simp [selector]
    · intro j _ hj
      simp [selector,Ne.symm hj]
    exact fun h => (h t.property).elim
  have hb (t : ↥(targets w)) : innerSize (middle 𝕜 w () t) = 1 := by
    unfold innerSize
    rw [sum_eq_single t.val]
    · rw [measure,sum_eq_single (⟨1,hw⟩ : Fin w)]
      · simp [middle,selector]
      · intro j _ hj
        have h : j.val ≠ 1 := fun hh => hj (Fin.ext hh)
        simp [middle,h]
      simp
    · intro j _ hj
      simp [measure,middle,selector,Ne.symm hj]
    exact fun h => (h t.property).elim
  rw [pooledPrice,Fintype.sum_unique]
  change ∑ t, outer w (selector 𝕜 w () t) * innerSize (middle 𝕜 w () t) *
    outer w (selector 𝕜 w () t) = (w:ℝ)
  simp only [ha,hb,mul_one]
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,targets,Nat.card_Ioc,Nat.sub_zero]

#print axioms all_group
#print axioms dense
#print axioms dense_price
end
end GrowthPacking
