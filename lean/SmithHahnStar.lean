import SmithHahnResidue
import SmithOverlapStage
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Field.ZMod

/-! A violation of the unrestricted ground-field product law in a specified
valued field with all real logarithmic lengths. -/
namespace SmithGauge.Hahn
open InseparableStar
open scoped NNReal
noncomputable section

abbrev Base := RatFunc (ZMod 2)
abbrev FieldModel := HahnSeries ℝ Base

theorem odd (b : Base) : b^2 ≠ RatFunc.X := by
  intro he
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at he
    exact RatFunc.X_ne_zero he.symm
  have hh := congrArg RatFunc.intDegree he
  rw [sq,RatFunc.intDegree_mul hb hb,RatFunc.intDegree_X] at hh
  omega

def parameter := lift (RatFunc.X : Base) RatFunc.X_ne_zero

def exampleTensor := funVal (parameter : FieldModel)

theorem no_root : ∀ t : Residue (val Base), t^2 ≠ residue (val Base) parameter :=
  nonsquare RatFunc.X_ne_zero odd

theorem example_ne : exampleTensor ≠ 0 :=
  fun h => nz _ (congrFun h (plane 1))

theorem strict_model (w : L → ℝ) (l : ℝ) (hw : ∀ i, 0 < w i) (hl : 0 < l) :
    treePrice (val Base) own exampleTensor w l = ↑(∑ i, w i * Real.log 2) ∧
    treePrice (val Base) own (physicalProduct exampleTensor exampleTensor) w l <
      treePrice (val Base) own exampleTensor w l + treePrice (val Base) own exampleTensor w l := by
  let _ : CharP (Residue (val Base)) 2 := two
  exact ⟨single_price _ _ no_root w l hw hl,strict_price _ _ no_root w l hw hl (dense Base)⟩

#print axioms odd
#print axioms example_ne
#print axioms no_root
#print axioms strict_model

end
end SmithGauge.Hahn
