import GrowthSeedUniform

/-! A group acting on the seeds gives a second obstruction. This one
allows completely arbitrary, nonlinear edge labels on the inputs. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {H G A : Type} [Fintype H] [DecidableEq H] [Fintype G] [AddCommGroup G]
  [Fintype A]

def label (X Y Z : H → H → G) (h : H) (i j k : H) := Z h i + X h j + Y h k

omit [DecidableEq H] in
/-- All matches lie in one translate of L, and membership in the
translate forces a match. Three anchored triangles give an injection. -/
theorem affine_pack (X Y Z : H → H → G) (d : G) (L : AddSubgroup G)
    [Fintype ↥L]
    (he : ∀ i j k l m o, X i m + Y j o + Z k l - d ∈ L ↔ i=l ∧ j=m ∧ k=o) :
    (Fintype.card H)^3 * Fintype.card ↥L ≤ Fintype.card G := by
  classical
  by_cases hn : Nonempty H
  · obtain ⟨h⟩ := hn
    let P (p : (H × H × H) × ↥L) := label X Y Z h p.1.1 p.1.2.1 p.1.2.2 + p.2
    have hm (i j k) : X i j + Y j k + Z k i - d ∈ L :=
      (he i j k i j k).mpr ⟨rfl,rfl,rfl⟩
    have hp : Function.Injective P := by
      rintro ⟨⟨i,j,k⟩,s⟩ ⟨⟨l,m,o⟩,t⟩ hh
      change label X Y Z h i j k + s.val = label X Y Z h l m o + t.val at hh
      have hv : label X Y Z h i j k - label X Y Z h l m o ∈ L := by
        have ha : label X Y Z h i j k - label X Y Z h l m o = t.val - s.val := by
          exact sub_eq_sub_iff_add_eq_add.mpr (hh.trans (add_comm _ _))
        exact ha.symm ▸ L.sub_mem t.property s.property
      have hx : X i m + Y j o + Z k l - d ∈ L := by
        have hu := L.sub_mem (L.add_mem (L.add_mem (L.add_mem (hm l m o)
          (L.sub_mem (hm i m h) (hm l m h))) (L.sub_mem (hm h j o) (hm h m o)))
          (L.sub_mem (hm l h k) (hm l h o))) hv
        unfold label at hu
        convert hu using 1
        abel
      obtain ⟨rfl,rfl,rfl⟩ := (he i j k l m o).mp hx
      have ht : s=t := Subtype.ext (add_left_cancel hh)
      rw [ht]
    have hr := Fintype.card_le_of_injective P hp
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod] at hr
    exact le_trans (le_of_eq (by ring)) hr
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp

def FourierSum (χ : G → A → ℂ) (w : A → ℂ) (g : G) := ∑ s, w s * χ g s

structure Labels (X Y Z : A → Matrix H H ℂ) (χ : G → A → ℂ) (w : A → ℂ) where
  x : H → H → G
  y : H → H → G
  z : H → H → G
  factors : ∀ i j k l m o, ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ s,
    X s i m * (Y s j o * Z s k l) = b * (w s * χ (x i m + y j o + z k l) s)

variable {a : ℝ} {X Y Z : A → Matrix H H ℂ} {χ : G → A → ℂ} {w : A → ℂ}

omit [Fintype G] [Fintype H] in
theorem Labels.profile (M : Labels X Y Z χ w) (h : GrowthCircuit.Uniform a X Y Z)
    (i j k l m o : H) :
    a * ‖FourierSum χ w (M.x i m + M.y j o + M.z k l)‖ =
      if i=l ∧ j=m ∧ k=o then 1 else 0 := by
  obtain ⟨b,hb,hs⟩ := M.factors i j k l m o
  have he := congrArg norm (h.game i j k l m o)
  simpa only [hs,← mul_sum,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1.le,hb,
    one_mul,apply_ite norm,norm_one,norm_zero,FourierSum] using he

/-- The superlevel set containing the matches can be smaller than the
nonzero set. Any intermediate affine coset suffices. -/
theorem Labels.affine (M : Labels X Y Z χ w) (h : GrowthCircuit.Uniform a X Y Z)
    (d : G) (L : AddSubgroup G) [Fintype ↥L]
    (high : ∀ g, a * ‖FourierSum χ w g‖ = 1 → g-d ∈ L)
    (live : ∀ g, g-d ∈ L → FourierSum χ w g ≠ 0) :
    (Fintype.card H)^3 * Fintype.card ↥L ≤ Fintype.card G := by
  apply affine_pack M.x M.y M.z d L
  intro i j k l m o
  have he := M.profile h i j k l m o
  constructor
  · intro hm
    by_contra hn
    rw [ite_eq_right hn] at he
    exact (mul_ne_zero h.1.ne' (norm_ne_zero_iff.mpr (live _ hm))) he
  · intro hm
    exact high _ (he.trans (ite_eq_left hm))

#print axioms affine_pack
#print axioms Labels.affine
end
end GrowthSeed
