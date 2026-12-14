import GrowthJoint
import GrowthSignedFull

/-! A single signed probability measure controlling the spans of both
lists in a resolution of the identity, and its lens specialization. -/
namespace GrowthJoint
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
  GrowthFraction GrowthLens GrowthSigned
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ]

section Abstract
variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u v : τ → I → 𝕜)
local notation "N" => (Fintype.card I : ℝ)

theorem law (U V : τ → Matrix I Unit 𝕜) (hid : ∑ t, U t * (V t)ᴴ = 1)
    (hu : ∀ (P : Matrix I I 𝕜) t, P *ᵥ u t = 0 → P * U t = 0)
    (hv : ∀ (P : Matrix I I 𝕜) t, P *ᵥ v t = 0 → P * V t = 0) (hN : 0 < N) :
    ∃ p : τ → ℝ, Law u (fun t => allowance (U t) (V t)) p ∧
      Law v (fun t => allowance (U t) (V t)) p := by
  classical
  let c := fun t => min 1 (allowance (U t) (V t))
  have hc (t) : 0 ≤ c t := le_min zero_le_one (GrowthSigned.bounds _ _).1
  obtain ⟨hl,hr⟩ := GrowthSigned.full u v U V hid hu hv
  obtain ⟨x,hx,hb,hd,hs⟩ := packing (dim u) (dim v) c
    (GrowthSigned.empty u) (GrowthSigned.empty v) (by intro; unfold dim; positivity)
    (by intro; unfold dim; positivity) hc (submod u) (submod v) (hl.trans hr.symm)
    (by rw [hl]; exact GrowthSigned.cover u v U V hid hu hv)
  rw [hl] at hs
  exact ⟨_,GrowthSigned.normalize u _ x hx hs hb hN,GrowthSigned.normalize v _ x hx hs hd hN⟩
end Abstract

variable {𝕜 : Type} [RCLike 𝕜] {ι σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)
variable (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))
local notation "Cap" => (fun p : τ × σ => g (Prod.fst p) * h (Prod.snd p) * corr A E (Prod.fst p) (Prod.snd p))

def right (p : τ × σ) (i : D) : 𝕜 := twist C F p.2 p.1 i ()

def price (p : τ × σ) :=
  allowance (((rows A g * (rows E h)ᴴ) p.1 p.2) • pair B G p.1 p.2) (twist C F p.2 p.1)

omit [Fintype τ] [Fintype σ] in
theorem price_bounds (p : τ × σ) :
    0 ≤ price B C F G A E p ∧ price B C F G A E p ≤ Cap p := by
  refine ⟨(GrowthSigned.bounds _ _).1,(GrowthSigned.bounds _ _).2.trans ?_⟩
  exact (GrowthLens.size B C F G p.1 p.2 _).trans_eq (entry B C F G A E _ _)

theorem exact_law (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ s, term (E s) (F s) (G s) = 1) (hn : 0 < n) :
    ∃ p : τ × σ → ℝ, Law (vectors B G) (price B C F G A E) p ∧
      Law (right C F) (price B C F G A E) p := by
  have hw : Y * rows A g = T := exact_frame A B C (fun _ => 1) g ha (fun _ => one_mul _)
  have hv : Z * rows E h = T := exact_frame E F G (fun _ => 1) h he (fun _ => one_mul _)
  let H := rows A g * (rows E h)ᴴ
  have hh : Y * H * Zᴴ = T*Tᴴ := by
    unfold H
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hw,hv]
  have hu := GrowthLens.expand B C F G H
  rw [hh,turn_target] at hu
  refine GrowthJoint.law (vectors B G) (right C F) _ _ hu.symm ?_ ?_ ?_
  · intro P t ht
    have hz : P * pair B G t.1 t.2 = 0 := by
      ext i j : 1
      cases j
      exact congrFun ht i
    rw [Matrix.mul_smul,hz,smul_zero]
  · intro P t ht
    ext i j : 1
    cases j
    exact congrFun ht i
  · simp only [Double,Fintype.card_prod,Nat.cast_mul]
    positivity

#print axioms law
#print axioms price_bounds
#print axioms exact_law
end
end GrowthJoint
