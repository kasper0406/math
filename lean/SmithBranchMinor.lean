import SmithBranchRich

/-! A fixed nonzero flattening minor guarantees full local support
in every basis. The chart may repeat its coordinate tuples. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
def atBit (t : Chart E (fun _ : Arm => Bit)) (a : E → K) (l : Arm) (x : Label) (i : Bit) :=
  act t a (fun _ => 1) (Function.update x l i)

def minor (t : Chart E (fun _ : Arm => Bit)) (a : E → K) (l : Arm) (x y : Label) :=
  atBit t a l x 0 * atBit t a l y 1 - atBit t a l x 1 * atBit t a l y 0

theorem minor_rich (a : E → K) (l : Arm) (x y : Label)
    (h : minor t a l x y ≠ 0) : Rich t a l := by
  intro G hG i
  by_contra! hz
  obtain ⟨j,hj⟩ : ∃ j : Bit, ∀ k : Bit, k ≠ i → k = j := by
    fin_cases i
    · exact ⟨1,by decide⟩
    exact ⟨0,by decide⟩
  let W := fun k => (G k)⁻¹
  let f (z : Label) := ∑ u : Label, (∏ k ∈ univ.erase l, W k (z k) (u k)) * act t a G u
  have he (z : Label) (m : Bit) : atBit t a l z m = W l m j * f z := by
    have hu := Flag.act_mul t a W G (Function.update z l m)
    have hm (k) : W k * G k = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG k))
    simp only [hm] at hu
    unfold atBit f
    rw [hu,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hne : u l = i
    · simp [hz u hne]
    rw [← mul_prod_erase _ _ (mem_univ l),Function.update_self,hj _ hne,mul_assoc]
    refine congrArg (W l m j * ·) (congrArg (· * act t a G u) ?_)
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  apply h
  simp only [minor,he]
  ring

variable [Fintype I]

theorem weighted (w : I → K) (l : Arm) (x : Label) (i : Bit) :
    atBit t (blend c w) l x i = ∑ j, w j * atBit t (c j) l x i :=
  (congrFun (computed (t := t) (c := c) (fun _ => 1) w) (Function.update x l i)).symm

theorem affine (u w : I → K) (l : Arm) (x : Label) (i : Bit) (z : K) :
    atBit t (blend c (fun j => (1-z)*u j + z*w j)) l x i =
      (1-z)*atBit t (blend c u) l x i + z*atBit t (blend c w) l x i := by
  simp only [weighted,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

#print axioms minor_rich
end
end SmithMixed.Flag.Joint.Branch
