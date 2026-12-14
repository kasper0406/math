import SmithDescentInterpolation
import SmithDescentRegular

/-! A sharper overhead using a power basis and interpolation nodes
with distinct residues. The number of labels is linear in the degree
and the number of scalar factors. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open Polynomial
variable {K L V E : Type} [Field K] [Field L] [Algebra K L] [Fintype V] [Fintype E]
    (b : PowerBasis K L) (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)

variable (hφ : ∀ x,w (algebraMap K L x) = v x) (hb : w b.gen ≤ 1)
    (hc : ∀ i x, v (b.basis.coord i x) ≤ w x)
    {m : ℕ} (a : Fin m → K) (ha : ∀ i,v (a i) ≤ 1)
    (hd : ∀ i j, i ≠ j → v (a i-a j) = 1)

def readOne := b.basis.coord ⟨0,b.dim_pos⟩

theorem read_one : readOne b 1 = 1 := by
  let i : Fin b.dim := ⟨0,b.dim_pos⟩
  have he : b.basis i = 1 := by rw [b.basis_eq_pow]; simp [i]
  change b.basis.coord i 1 = 1
  rw [← he,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]

open scoped Classical in
def ofNodes (x₀ : V) (E : Type) [Fintype E] (hm : need b V E ≤ m)
    (hφ : ∀ x,w (algebraMap K L x) = v x) (hb : w b.gen ≤ 1)
    (hc : ∀ i x, v (b.basis.coord i x) ≤ w x)
    (ha : ∀ i,v (a i) ≤ 1) (hd : ∀ i j, i ≠ j → v (a i-a j) = 1) :
    Recipe v w (algebraMap K L) V E := by
  let π := readOne b
  let f (z : Fin m) (i : V) := if i = x₀ then coeffProj b a π z else 1
  refine {
    m := m
    positive := (show 0 < need b V E from Nat.succ_pos _).trans_le hm
    out := π.toAddMonoidHom
    left := ?_
    f := fun j i x => f j i * eval (a j) (lift b x)
    g := fun j _ y => eval (a j) (lift b y)
    split := ?_
    α := fun _ => 0
    β := fun _ => 0
    tableBound := ?_
    bond := ?_ }
  · intro x
    change readOne b (algebraMap K L x) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,read_one,smul_eq_mul,mul_one]
  · intro x y
    have hinj : Function.Injective a := by
      intro i j he
      by_contra hn
      simpa [he] using hd i j hn
    change π _ = _
    rw [interpolate b a π x y hm hinj]
    apply sum_congr rfl
    intro i _
    rw [prod_mul_distrib]
    simp [f]
  · intro j i x
    rw [Real.exp_zero,one_mul]
    apply NNReal.coe_le_coe.mpr
    rw [map_mul]
    refine (mul_le_of_le_one_left zero_le ?_).trans (lift_le b v w hc _ (ha j) x)
    unfold f
    split
    · exact coeffProj_le b v w a π hφ hb (hc _) ha hd _
    simp
  · intro j i y
    rw [Real.exp_zero,one_mul]
    exact NNReal.coe_le_coe.mpr (lift_le b v w hc _ (ha j) y)

variable [DecidableEq V] [DecidableEq E] (owner : Half E → V) (p : E → ℝ)
    {Q : V → Type} [∀ x,Fintype (Q x)]

include hφ hb hc ha hd in
theorem node_bound (h : TreeIncidence owner) (hp : ∀ e, 0 < p e) (hm : need b V E ≤ m)
    (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    treeInf v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) +
      ∑ e, Real.log m / p e := by
  obtain ⟨x₀⟩ := h.inhabited
  let R := ofNodes b v w a x₀ E hm hφ hb hc ha hd
  have ht : R.tax p = ∑ e, Real.log m / p e := by
    change (∑ _ : V, (0:ℝ)) + (∑ e, (0 + Real.log m / p e)) = _
    simp
  rw [← ht]
  exact R.bound owner p h hp F i hi

#print axioms ofNodes
#print axioms node_bound
end
end SmithGauge.Descent
