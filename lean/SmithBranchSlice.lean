import SmithBranchChange
import SmithBranchPencil

/-! Any binary three-leg tensor over an algebraically closed field
admits bases in which the first slice is supported on a single cell. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}

def triples : (Bit × Bit × Bit) ≃ Label where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv x := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

theorem eta (x : Label) : ![x 0,x 1,x 2] = x := triples.apply_symm_apply x

def row (t : Chart E (fun _ : Arm => Bit)) (a : E → K) (i : Bit) : Mat K :=
  Matrix.of fun j k => act t a (fun _ => 1) ![i,j,k]

theorem formula (a : E → K) (G : Arm → Mat K) (x : Label) :
    act t a G x =
      (G 1 * (G 0 (x 0) 0 • row t a 0 + G 0 (x 0) 1 • row t a 1) * (G 2)ᵀ) (x 1) (x 2) := by
  have he := Flag.act_mul t a G (fun _ => 1) x
  simp only [Matrix.mul_one] at he
  rw [he,← Equiv.sum_comp triples,Fintype.sum_prod_type]
  have htr (y : Bit × Bit × Bit) : triples y = ![y.1,y.2.1,y.2.2] := rfl
  simp [htr,Fintype.sum_prod_type,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Arm,Bit,row,Matrix.mul_apply]
  ring

def Thin (T : Label → K) : Prop :=
  ∀ x, T x ≠ 0 → x 0 = 0 → x 1 = 0 ∧ x 2 = 0

theorem thin [IsAlgClosed K] (t : Chart E (fun _ : Arm => Bit)) (a : E → K) :
    ∃ G : Arm → Mat K, (∀ l, (G l).det ≠ 0) ∧ Thin (act t a G) := by
  obtain ⟨G,hg,h⟩ := singular (row t a 0) (row t a 1)
  obtain ⟨U,V,hu,hv,hr⟩ := concentrate _ h
  refine ⟨![G,U,V],?_,?_⟩
  · intro l
    fin_cases l
    · exact hg
    · exact hu
    exact hv
  intro x hx he
  rw [formula,he] at hx
  exact hr _ _ hx

#print axioms thin
end
end SmithMixed.Flag.Joint.Branch
