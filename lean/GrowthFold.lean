import GrowthLow
import GrowthCut
import GrowthSpreadNextRank

/-! Arrange the first coefficient on the row side. A projection of
its coefficient space becomes ordinary left multiplication. Rank-one
second and third coefficients then cost at most one rank per term. -/
namespace GrowthFold
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "V" => Matrix Unit ι 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card τ : ℝ)

abbrev Table (ι 𝕜 : Type*) := Matrix (ι × ι) ((ι × ι) × (ι × ι)) 𝕜

def fold (T : Table ι 𝕜) : W :=
  Matrix.of fun x y => T x.1 ((y.1.2,y.2),(x.2,y.1.1))

def order (ι : Type) :
    (((ι × ι) × ι) × ((ι × ι) × ι)) ≃ ((ι × ι) × ((ι × ι) × (ι × ι))) where
  toFun x := (x.1.1,((x.2.1.2,x.2.2),(x.1.2,x.2.1.1)))
  invFun x := ((x.1,x.2.2.1),((x.2.2.2,x.2.1.1),x.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem isometry (T : Table ι 𝕜) : ‖fold T‖ = ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [rowSquare, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (order ι) (fun x => ‖T x.1 x.2‖^2)

theorem left (P : U) (T : Table ι 𝕜) :
    fold (P*T) = (P ⊗ₖ (1 : M))*fold T := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  simp [fold, Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply]

def flat (A : τ → Matrix ι ι 𝕜) := Matrix.of fun (x : ι × ι) t => A t x.1 x.2

variable (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
local notation "D" => ((∑ t, g t) - n^3)

def pack := block g (flat A) (flat B) (flat C)

omit [Fintype ι] in
include hg hid in
theorem exact_fold : fold (pack A B C g) = 1 := by
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,p⟩,q⟩ : 1
  have he := congrArg (fun T => T (i,p,k) (l,j,q)) hid
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,Matrix.one_apply,
    Prod.mk.injEq] at he
  simp only [pack,fold,Matrix.of_apply,block_apply g hg,flat,he,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> grind

def apply (P : U) (a : M) : M :=
  Matrix.of fun i j => ∑ z : ι × ι, P (i,j) z * a z.1 z.2

omit [DecidableEq ι] in
include hg in
theorem trace (P : U) : (fold (P * pack A B C g)).trace =
    ∑ t, (g t : 𝕜) * (apply P (A t) * (B t*C t)).trace := by
  have he : P*pack A B C g = pack (fun t => apply P (A t)) B C g := by
    unfold pack block
    rw [← Matrix.mul_assoc,← weighted_mul]
    rfl
  rw [he]
  simp only [Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply,fold,Matrix.of_apply,pack,
    block_apply g hg,flat, Matrix.mul_apply,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]

omit [DecidableEq ι] in
include hg in
theorem rank (P : U) (x y z w : τ → Matrix Unit ι 𝕜)
    (hB : ∀ t, B t = (x t)ᴴ * y t) (hC : ∀ t, C t = (z t)ᴴ * w t) :
    (fold (P * pack A B C g)).rank ≤ Fintype.card τ := by
  let L : Matrix ((ι × ι) × ι) τ 𝕜 := Matrix.of fun i t =>
    apply P (A t) i.1.1 i.1.2 * star (z t () i.2)
  let H : Matrix τ ((ι × ι) × ι) 𝕜 := Matrix.of fun t j =>
    g t * (w t () j.1.1 * (star (x t () j.1.2) * y t () j.2))
  have he : P*pack A B C g = pack (fun t => apply P (A t)) B C g := by
    unfold pack block
    rw [← Matrix.mul_assoc,← weighted_mul]
    rfl
  suffices hh : fold (P*pack A B C g) = L*H by
    rw [hh]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  rw [he]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  simp only [fold,pack,Matrix.of_apply,block_apply g hg,flat,Matrix.mul_apply,L,H]
  refine sum_congr rfl fun t _ => ?_
  rw [hB,hC]
  simp only [Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply]
  ring

#print axioms rank
#print axioms exact_fold
#print axioms trace

end
end GrowthFold
