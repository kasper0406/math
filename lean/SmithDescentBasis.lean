import SmithDescentBound

/-! Expanding in a basis gives a bounded formula with one basis index
per vertex and per edge. An arbitrary normalized linear projection
is enough, including in inseparable characteristic. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal Classical
noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
    (b : Module.Basis I K L) (π : L →ₗ[K] K) (V E : Type) [Fintype V] [Fintype E]

abbrev Grid (I V E : Type) := (V → I) × (E → I)

def weight (z : Grid I V E) := π ((∏ x, b (z.1 x)) * ∏ e, b (z.2 e))

variable {V E}

theorem expand_one (x : V → L) :
    (∏ i, x i) = ∑ z : V → I, (∏ i, b.coord (z i) (x i)) • (∏ i, b (z i)) := by
  calc
    _ = ∏ i, ∑ j : I, b.coord j (x i) • b j :=
      prod_congr rfl fun i _ => (b.sum_repr (x i)).symm
    _ = _ := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun z _ => by simp only [Algebra.smul_def,prod_mul_distrib,map_prod]

theorem expand_all (x : V → L) (y : E → L) :
    π ((∏ i, x i) * ∏ j, y j) =
      ∑ z : Grid I V E, weight b π V E z * (∏ i, b.coord (z.1 i) (x i)) *
        ∏ j, b.coord (z.2 j) (y j) := by
  rw [expand_one b x,expand_one b y,sum_mul_sum,map_sum,Fintype.sum_prod_type]
  simp only [map_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold weight
  ring

variable (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)

def ofBasis (x₀ : V) (E : Type) [Fintype E] (hπ : π 1 = 1) (a c : ℝ)
    (ha : ∀ i x, (v (b.coord i x) : ℝ) ≤ Real.exp a * w x)
    (hc : ∀ z, (v (weight b π V E z) : ℝ) ≤ Real.exp c) :
    Recipe v w (algebraMap K L) V E := by
  let e := (Fintype.equivFin (Grid I V E)).symm
  let f (z : Grid I V E) (i : V) := if i = x₀ then weight b π V E z else 1
  have hn : Nonempty I := by
    by_contra! h
    exact one_ne_zero ((b.forall_coord_eq_zero_iff).mp fun i => isEmptyElim i)
  refine {
    m := Fintype.card (Grid I V E)
    positive := Fintype.card_pos
    out := π.toAddMonoidHom
    left := ?_
    f := fun j i x => f (e j) i * b.coord ((e j).1 i) x
    g := fun j i y => b.coord ((e j).2 i) y
    split := ?_
    α := fun i => (if i = x₀ then c else 0) + a
    β := fun _ => a
    tableBound := ?_
    bond := fun j i y => ha _ y }
  · intro x
    change π (algebraMap K L x) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hπ,smul_eq_mul,mul_one]
  · intro x y
    change π _ = _
    rw [expand_all b π x y,← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [prod_mul_distrib]
    simp [f]
  · intro j i x
    rw [map_mul,NNReal.coe_mul,Real.exp_add,mul_assoc]
    refine mul_le_mul ?_ (ha _ _) (by positivity) (by positivity)
    by_cases he : i = x₀
    · simpa only [f,ite_eq_left he] using hc (e j)
    simp [f,he]

theorem ofBasis_tax (x₀ : V) (E : Type) [Fintype E] (hπ : π 1 = 1) (a c : ℝ)
    (ha : ∀ i x, (v (b.coord i x) : ℝ) ≤ Real.exp a * w x)
    (hc : ∀ z, (v (weight b π V E z) : ℝ) ≤ Real.exp c) (p : E → ℝ) :
    (ofBasis b π v w x₀ E hπ a c ha hc).tax p =
      c + Fintype.card V * a + ∑ e, (a + Real.log (Fintype.card (Grid I V E)) / p e) := by
  simp [Recipe.tax,ofBasis,sum_add_distrib]

#print axioms ofBasis
#print axioms ofBasis_tax
end
end SmithGauge.Descent
