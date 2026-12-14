import GrowthCrossWalshPinch

/-! A free parity bit gives a missing half-side block in the
nine-fourths family. Optimal exact repairs require cubic size. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {H τ : Type} [Fintype H] [DecidableEq H] [AddCommGroup H] [Fintype τ]
local notation "Gr" => ZMod 2 × H
local notation "Ix" => Side (ZMod 2 × H)
local notation "n" => (Fintype.card (Side (ZMod 2 × H)) : ℝ)
local notation "T" => ListIndex (ZMod 2 × H)
local notation "s" => (shift (G:=ZMod 2 × H))
local notation "M" => Matrix (Side (ZMod 2 × H)) (Side (ZMod 2 × H)) ℂ

abbrev Half (H : Type) := (ZMod 2 × H) × H × (ZMod 2 × H) × (ZMod 2 × H)

def parity : (ZMod 2 × Half H) ≃ Ix where
  toFun x := (x.2.1,(x.1,x.2.2.1),x.2.2.2)
  invFun x := (x.2.1.1,x.1,x.2.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem absent (q : Half H × Half H × Half H) :
    merge parity (0,0,1) q ∉ occupied s := by
  let : DecidableEq Ix := inferInstance
  intro hh
  unfold occupied at hh
  rw [mem_image] at hh
  obtain ⟨t,_,he⟩ := hh
  have ha := congrArg (fun x : Ix × Ix × Ix => x.1.2.1.1) he
  have hb := congrArg (fun x : Ix × Ix × Ix => x.2.1.2.1.1) he
  have hc := congrArg (fun x : Ix × Ix × Ix => x.2.2.2.1.1) he
  simp only [link,merge,parity,Equiv.coe_fn_mk,Prod.fst_add,Prod.snd_add,shift,
    Prod.fst_zero] at ha hb hc
  simp [ha,hb] at hc

theorem cubic (D : M) (hD : Frame D) (X Y Z : τ → M)
    (he : ∑ t, term (X t) (Y t) (Z t) = gap D s)
    (hr : 8 * Fintype.card τ < Fintype.card Ix ^ 3) :
    2 * (n^3 - (Fintype.card T:ℝ)) < ∑ t, growth (X t) (Y t) (Z t) := by
  have hn : Fintype.card Ix = 2 * Fintype.card (Half H) := by
    rw [← Fintype.card_congr (parity (H:=H)),Fintype.card_prod,ZMod.card]
  have hm : (Fintype.card Gr:ℝ) ≤ n := by
    have hg : 0 < Fintype.card Gr := Fintype.card_pos
    simp only [Side,Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
  have hc : Fintype.card τ < Fintype.card (Half H)^3 := by
    rw [hn,mul_pow] at hr
    omega
  exact repair_strict parity s D hD (fun i j h => congrArg Prod.fst h) hm X Y Z he
    (0,0,1) absent hc

#print axioms absent
#print axioms cubic
end
end GrowthCross.Walsh
