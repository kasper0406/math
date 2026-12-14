import GrowthMaskNear

/-! Any arbitrary linear decoder after two monomial maps into an abelian
group algebra requires group order at least n^(5/2). No bias hypothesis. -/
namespace GrowthMask
open Finset Matrix GrowthSeed
noncomputable section

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
    {x y : H → H → G}

/-- A label used by a required product can only be reused by products
for that very same output. There is no requirement on unused labels. -/
def Decodes (x y : H → H → G) : Prop :=
  ∀ i j k l m o h, x i j + y m o = x l h + y h k → i=l ∧ j=m ∧ k=o

omit [Fintype G] [Fintype H] in
theorem Decodes.separates (hd : Decodes x y) : Separates x y (fun _ _ => 0) := by
  intro i j k l m o h hh
  exact hd i j k l m o h (add_right_cancel hh)

/-- The total number of collisions of required products is at most n |G|. -/
theorem Decodes.collisions [DecidableEq G] (hd : Decodes x y) :
    (∑ l, ∑ k, ∑ h, ∑ i, ∑ o, ∑ j,
      if x i j + y j o = x l h + y h k then (1:ℝ) else 0) ≤
      (Fintype.card H:ℝ)*Fintype.card G := by
  classical
  have he (l k h : H) :
      (∑ i, ∑ o, ∑ j, if x i j + y j o = x l h + y h k then (1:ℝ) else 0) =
      ∑ j, if x l j + y j k = x l h + y h k then (1:ℝ) else 0 := by
    refine (sum_eq_single l ?_ (by simp)).trans (sum_eq_single k ?_ (by simp))
    · intro i _ hi
      refine sum_eq_zero fun o _ => sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => hi (hd i j k l j o h ha).1
    · intro o _ ho
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => ho (hd l j k l j o h ha).2.2.symm
  have hb := sum_le_sum (s:=univ) (fun h _ => hd.separates.anchor h)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hb
  simp only [he]
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun l _ => ?_
  simp only [triangle,add_zero]
  exact sum_comm

theorem Decodes.order (hd : Decodes x y) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 := by
  classical
  by_cases hn : Nonempty H
  · let t (p : H × H × H) := x p.1 p.2.2 + y p.2.2 p.2.1
    have hh := multiplicity t (fun _ => 1)
    simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
      Nat.cast_mul,Fintype.sum_prod_type,t] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_right hd.collisions (by positivity))
    have ht : (Fintype.card H:ℝ)^5 ≤ (Fintype.card G:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
      convert hb using 1 <;> ring
    exact_mod_cast ht
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp

/-- Arbitrary linear postprocessing of an abelian convolution of two
monomially encoded matrices, including arbitrary nonzero input weights. -/
theorem monomial {𝕜 : Type} [Field 𝕜] [DecidableEq H] (u v : H → H → 𝕜)
    (D : H → H → G → 𝕜)
    (h : ∀ i j k l m o, u i j * v m o * D l k (x i j + y m o) =
      if i=l ∧ j=m ∧ k=o then 1 else 0) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 := by
  apply Decodes.order (x:=x) (y:=y)
  intro i j k l m o a he
  by_contra ht
  have hm (p q r) := h p q r p q r
  simp only [and_self,ite_true] at hm
  have hu : u i j ≠ 0 := by
    intro hz
    simpa [hz] using hm i j k
  have hv : v m o ≠ 0 := by
    intro hz
    simpa [hz] using hm i m o
  have hd : D l k (x l a + y a k) ≠ 0 := by
    intro hz
    simpa [hz] using hm l a k
  have hb := h i j k l m o
  rw [ite_eq_right ht,he] at hb
  exact mul_ne_zero (mul_ne_zero hu hv) hd hb

variable {χ : G → G → ℂ} {a ε r e : ℝ} {w : G → ℂ}
    {X Y Z : G → Matrix H H ℂ}

theorem PairGap.order {V : H → H → G → ℂ} (hg : PairGap χ V x y r e)
    (hr : e < r) : Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 := by
  apply Decodes.order (x:=x) (y:=y)
  intro i j k l m o h hh
  by_contra ht
  have ha := (hg i m k l j o).2 (fun p => ht ⟨p.1,p.2.1.symm,p.2.2⟩)
  have hb := (hg l h k l h k).1 ⟨rfl,rfl,rfl⟩
  rw [hh] at ha
  exact (not_le_of_gt hr) (hb.trans ha)

theorem PairNear.order [DecidableEq H] (hn : PairNear X Y χ w x y ε)
    (h : GrowthCircuit.Uniform a X Y Z) (hb : 2*ε < (Fintype.card G * a)⁻¹) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 :=
  (hn.gap h).order (rescale (H:=H) hb h.1).1

#print axioms Decodes.order
#print axioms monomial
#print axioms PairNear.order
end
end GrowthMask
