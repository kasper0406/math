import SmithRootPhysical

/-! Transforming the three leaf indices by an integral isometry
while preserving the passive copy at the center. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K A I : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype I]

def leaves (U : Matrix A A K) : V → Matrix A A K
  | none => 1
  | some _ => U

def sparse (c : I → K) (z : I → L → A) (x : V → A) :=
  ∑ e, if z e = (fun i => x (some i)) then c e else 0

theorem leaf_sparse (U : Matrix A A K) (c : I → K) (z : I → L → A) (x : V → A) :
    physicalMap (leaves U) (sparse c z) x =
      ∑ e, c e * ∏ l, U (x (some l)) (z e l) := by
  let f : (V → A) ≃ A × (L → A) := Equiv.piOptionEquivProd
  rw [physicalMap,← Equiv.sum_comp f.symm,Fintype.sum_prod_type]
  simp only [sparse,mul_sum]
  rw [sum_comm]
  have he (y : L → A) (a : A) (i : L) : f.symm (a,y) (some i) = y i := rfl
  have hn (y : L → A) (a : A) : f.symm (a,y) none = a := rfl
  simp only [Fintype.prod_option,he,hn,leaves,Matrix.one_apply,ite_mul,zero_mul,one_mul]
  conv_lhs => arg 2; ext y; rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [mul_ite,mul_comm (c e)]

theorem leaf_iso (v : Valuation K ℝ≥0) (U W : Matrix A A K) (F : (V → A) → K)
    (hi : W * U = 1) (hu : ∀ i j, v (U i j) ≤ 1) (hw : ∀ i j, v (W i j) ≤ 1)
    (u : L → ℝ) (l : ℝ) (hp : ∀ i, 0 < u i) (hl : 0 < l) :
    treePrice v own (physicalMap (leaves U) F) u l = treePrice v own F u l := by
  refine tree.physical_iso v own (leaves U) F (leaves W) ?_ ?_ ?_ u l hp hl
  · intro x; cases x <;> simp [leaves,hi]
  · intro x i j
    cases x
    · by_cases h : i = j <;> simp [leaves,Matrix.one_apply,h]
    exact hu i j
  intro x i j
  cases x
  · by_cases h : i = j <;> simp [leaves,Matrix.one_apply,h]
  exact hw i j

theorem single_map (s : K) (U : Matrix D D K) (x : V → D) :
    physicalMap (leaves U) (funVal s) x =
      SmithMixed.act form (SmithMixed.Flag.Inseparable.coeff s) (fun _ => U) (fun i => x (some i)) :=
  leaf_sparse U (amps s) (fun e l => form.ix l e) x

theorem product_sparse (s t : K) :
    physicalProduct (funVal s) (funVal t) =
      sparse (fun e : Fin 4 × Fin 4 => amps s e.1 * amps t e.2)
        (fun e l => (form.ix l e.1,form.ix l e.2)) := by
  funext x
  simp only [physicalProduct,funVal,sparse,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  simp [funext_iff,Prod.ext_iff,forall_and,ite_and,ite_mul,mul_ite,L]
  split_ifs <;> rfl

theorem square_map (s : K) (x : V → J) :
    physicalMap (leaves (shear s)) (physicalProduct (funVal s) (funVal s)) x =
      square s (fun i => x (some i)) := by
  rw [product_sparse,leaf_sparse]
  rfl

#print axioms single_map
#print axioms square_map
end
end SmithGauge.InseparableStar.Root
