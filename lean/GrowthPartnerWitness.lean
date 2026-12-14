import GrowthPartnerMinor

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype τ]

def Matched (x y : τ → V) (s : Finset τ) (m : ℕ) : Prop :=
  ∃ (r c : Fin m → J) (p : Fin m → τ), Function.Injective r ∧ Function.Injective c ∧
    Function.Injective p ∧ (∀ i, p i ∈ s ∧ y (p i) (c i) () ≠ 0) ∧
    ((table x).submatrix r p).det ≠ 0

omit [DecidableEq J] in
theorem match_rank (x y : τ → V) (s : Finset τ) :
    Matched x y s (batch x y s).rank := by
  classical
  let L := batch x y s
  obtain ⟨r,c,hr,hc,hm⟩ := minor L
  let X := (table x).submatrix r id
  let Z : Matrix τ (Fin L.rank) 𝕜 := of fun t i => if t ∈ s then y t (c i) () else 0
  have he : L.submatrix r c = X*Z := by
    ext i j : 1
    change (batch x y s) (r i) (c j) = (X * Z) i j
    rw [Matrix.mul_apply]
    simp [batch,X,Z,table,Matrix.sum_apply,Matrix.mul_apply,mul_ite]
  rw [he] at hm
  obtain ⟨p,hp,ht,hu⟩ := pick X Z hm
  refine ⟨r,c,p,hr,hc,hp,fun i => ?_,ht⟩
  have hi := hu i
  simp only [Z,of_apply,ne_eq] at hi
  split at hi
  · exact ⟨by assumption,hi⟩
  · contradiction

theorem witness (x y v : τ → V) (s : Finset τ) {d : ℝ} (hd : 0 ≤ d)
    (h : ‖batch x y s + (d:𝕜) • (1:M)‖ ≤ Real.sqrt q * (d/8)) :
    ∃ m : ℕ, Matched x v s m ∧ 7/8*d*q ≤ d*m +
      ∑ t ∈ s, min d (‖x t‖ * ‖y t-v t‖) := by
  refine ⟨_,match_rank x v s,?_⟩
  have he : batch x v s + batch x (y-v) s = batch x y s := by
    simp only [batch,← sum_add_distrib,Pi.sub_apply,transpose_sub,Matrix.mul_sub,add_sub_cancel]
  exact clip _ x (y-v) s hd (by rwa [he])

#print axioms witness

end
end GrowthPartner
