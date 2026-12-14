import GrowthCrossWalshBudget

/-! Rotating back yields the original lists, including their
unmatched support defect. -/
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

def undo (X : M) := Dᵀ * X * D

omit [AddCommGroup ι] in
theorem undo_cell (hD : Frame D) (p : I) :
    undo D (cell D p) = GrowthFilter.unit p := by
  have he : cell D p = D * GrowthFilter.unit p * Dᵀ := by
    cases p
    ext i j
    simp [cell,Matrix.mul_apply,GrowthFilter.unit,Prod.mk.injEq,ite_and,mul_ite,ite_mul]
  unfold undo
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,columns D hD,Matrix.one_mul,
    Matrix.mul_assoc,columns D hD,Matrix.mul_one]

omit [Nonempty J] in
theorem undo_all (hD : Frame D) :
    (fun t => undo D (A t)) = GrowthLatin.first (J:=J) ∧
    (fun t => undo D (B t)) = GrowthLatin.second s ∧
    (fun t => undo D (C t)) = GrowthLatin.third s := by
  refine ⟨?_,funext fun t => undo_cell D hD (y s t.1 t.2),
    funext fun t => undo_cell D hD (z s t.1 t.2)⟩
  ext t : 1
  rw [fstLeg,GrowthLatin.first,← undo_cell D hD,undo,undo,Matrix.mul_smul,Matrix.smul_mul]

omit [Nonempty J] in
theorem distinct (hD : Frame D) (hs : Function.Injective s) :
    Function.Injective (fun t : T => (A t,B t,C t)) := by
  intro t u he
  obtain ⟨ha,hb,hc⟩ := undo_all s D hD
  have hu : Function.Injective (GrowthFilter.unit (ι:=ι)) := by
    intro i j hh
    by_contra hn
    have := congrArg (fun X => X i.1 i.2) hh
    simp [GrowthFilter.unit,hn] at this
  have he' := congrArg (fun a : M × M × M => (undo D a.1,undo D a.2.1,undo D a.2.2)) he
  change (undo D (A t),undo D (B t),undo D (C t)) = (undo D (A u),undo D (B u),undo D (C u)) at he'
  simp only [congrFun ha,congrFun hb,congrFun hc,Prod.mk.injEq,GrowthLatin.first,
    GrowthLatin.second,GrowthLatin.third] at he'
  have hn : ((n/m:ℝ):ℂ) ≠ 0 := by
    have : Nonempty J := ⟨t.1⟩
    exact_mod_cast (show n/m ≠ 0 by positivity)
  have he1 := hu (smul_right_injective _ hn he'.1)
  exact GrowthLatin.distinct s hs (Prod.ext he1 (Prod.ext (hu he'.2.1) (hu he'.2.2)))

#print axioms undo_all
#print axioms distinct
end
end GrowthCross.Walsh
