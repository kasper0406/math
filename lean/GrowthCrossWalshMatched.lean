import GrowthCrossWalshTable

/-! The rearranged operator agrees with the identity on all entries
whose row and column share any of the three coordinates. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι) (D : Matrix ι ι ℂ)
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

theorem matched (hD : Frame D) (i j k a b c : ι) (h : i = a ∨ j = b ∨ k = c) :
    table s D (i,j,k) (a,b,c) = (1 : Matrix (ι × ι × ι) (ι × ι × ι) ℂ) (i,j,k) (a,b,c) := by
  rw [entry]
  rcases h with rfl|rfl|rfl
  · refine (sum_congr rfl ?_).trans ((block D (y s) hD j k b c).trans ?_)
    · intro t _
      simp only [hD.level,y,Equiv.coe_fn_mk]
      ring
    simp [Matrix.one_apply]
  · refine (sum_congr rfl ?_).trans ((block D (z s) hD k i c a).trans ?_)
    · intro t _
      simp only [hD.level,z,Equiv.coe_fn_mk]
      ring
    simp [Matrix.one_apply,and_comm]
  refine (sum_congr rfl ?_).trans ((block D (fun _ : J => Equiv.refl I) hD i j a b).trans ?_)
  · intro t _
    simp only [hD.level,Equiv.refl_apply]
    ring
  simp [Matrix.one_apply]

open GrowthConditional

theorem single_exact (hD : Frame D) (i : ι) :
    ∑ t : T, oneX A C i t * (oneY B t)ᵀ = 1 := by
  ext ⟨j,k⟩ ⟨a,b⟩
  have he := matched s D hD i a k i j b (Or.inl rfl)
  simp only [table,Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq,true_and] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,oneX,oneY,transpose_apply,of_apply,
    Fintype.sum_unique,Matrix.one_apply,Prod.mk.injEq]
  refine (sum_congr rfl fun t _ => ?_).trans (he.trans ?_)
  · ring
  split_ifs <;> grind

theorem pair_exact (hD : Frame D) (u : I) :
    ∑ t : T, twoX A u t * (twoY B C u t)ᵀ = 1 := by
  ext j a
  have he := matched s D hD u.1 a u.2 u.1 j u.2 (Or.inl rfl)
  simp only [table,Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq,true_and,and_true] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,twoX,twoY,transpose_apply,of_apply,
    Fintype.sum_unique,Matrix.one_apply]
  simpa only [eq_comm (a:=j) (b:=a)] using he

#print axioms matched
#print axioms single_exact
#print axioms pair_exact
end
end GrowthCross.Walsh
