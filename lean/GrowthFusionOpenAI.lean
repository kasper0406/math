import GrowthFusionInternal

/-! Exact shared identities for the original unpadded map of
OpenAI, Proposition 3.1. Arbitrary nonzero phases and interpolation points. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthRoute GrowthRoute.Direct
noncomputable section

variable {q b : ℕ} {I J K A ρ : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype ρ]

def mode (z : Fin q → ℂ) (u : ℂ) (f d : Fin q → ℤ) := (∏ l, z l ^ f l) * u ^ ∑ l, d l

def fx (j : W q b) (l : Fin q) : ℤ := 2 * (j l).val
def fy (h i : W q b) (l : Fin q) : ℤ := (i l).val - 2 * ((h l).val : ℤ)
def fz (k : W q b) (l : Fin q) : ℤ := -((k l).val : ℤ)
def dx (j : W q b) (l : Fin q) : ℤ := ((j l).val : ℤ)^2 + 2 * (j l).val
def dy (h i : W q b) (l : Fin q) : ℤ :=
  ((h l).val+1 : ℤ) * (i l).val - ((h l).val : ℤ)^2 - 2 * (h l).val
def dz (h k : W q b) (l : Fin q) : ℤ := -((h l).val+1 : ℤ) * (k l).val

theorem factor_coeff (z : Fin q → ℂ) (u : ℂ) (hz : ∀ l, z l ≠ 0) (hu : u ≠ 0)
    (h j i k : W q b) :
    coeff z u h (j,i,k) =
      mode z u (fx j) (dx j) * (mode z u (fy h i) (dy h i) * mode z u (fz k) (dz h k)) := by
  have hf (l : Fin q) : freq h (j,i,k) l = fx j l + (fy h i l + fz k l) := by
    simp only [freq,fx,fy,fz]; ring
  have hd : degree h (j,i,k) = ∑ l, (dx j l + (dy h i l + dz h k l)) := by
    unfold degree
    refine sum_congr rfl fun l _ => ?_
    simp only [freq,dx,dy,dz]; ring
  simp only [coeff,hd,hf,sum_add_distrib,zpow_add₀ hu,zpow_add₀ (hz _),prod_mul_distrib,mode]
  ring

theorem openai (β : A → Type) [∀ a, Fintype (β a)]
    (v : A → ρ → Full ℂ (W q b) (W q b) I J K)
    (z : ∀ a, β a → Fin q → ℂ) (u g : ∀ a, β a → ℂ)
    (hz : ∀ a t l, z a t l ≠ 0) (hu : ∀ a t, u a t ≠ 0)
    (he : ∀ p a h w, entry (fiber p ∘ v a) h w =
      ∑ t, g a t * coeff (z a t) (u a t) h w)
    (hid : ∀ p h, ∑ a, matched (fiber p ∘ v a) h = 1) :
    (Fintype.card (I × J × K) : ℝ)^2 * ((b:ℝ)^q)^6 ≤
      (∑ a, growth (v a))^2 * ∑ a, (Fintype.card (β a) : ℝ)^2 := by
  have hh : ((b:ℝ)^q)^6 =
      ((Fintype.card (W q b) : ℝ) * Fintype.card (W q b))^3 := by
    simp [W]; ring
  rw [hh]
  refine internal_maps β v (fun p a => ?_) hid
  let m t := mode (z a t) (u a t)
  refine ⟨fun t j => g a t * m t (fx j) (dx j),fun t h i => m t (fy h i) (dy h i),
    fun t h k => m t (fz k) (dz h k),?_⟩
  intro h j i k
  rw [he]
  refine sum_congr rfl fun t _ => ?_
  rw [factor_coeff _ _ (hz a t) (hu a t),mul_assoc]

#print axioms factor_coeff
#print axioms openai
end
end GrowthFusion
