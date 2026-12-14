import SmithDescentBasis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerBasis

/-! Simultaneous evaluation of every vertex and edge scalar as a
polynomial of degree at most d−1. A single interpolation suffices. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open Polynomial
variable {K L V E : Type} [Field K] [Field L] [Algebra K L] [Fintype V] [Fintype E]
    (b : PowerBasis K L) (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)

def lift (x : L) : K[X] :=
  ∑ i : Fin b.dim, C (b.basis.coord i x) * X ^ (i:ℕ)

theorem lift_eq (x : L) : aeval b.gen (lift b x) = x := by
  calc
    _ = ∑ i : Fin b.dim, (b.basis.repr x i) • b.basis i := by
      simp only [lift,map_sum,map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,
        b.basis_eq_pow,Module.Basis.coord_apply]
    _ = _ := b.basis.sum_repr _

theorem lift_deg (x : L) : (lift b x).natDegree ≤ b.dim-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

theorem prod_deg (x : V → L) :
    (∏ i, lift b (x i)).natDegree ≤ Fintype.card V * (b.dim-1) := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => lift_deg b (x i))

def need (V E : Type) [Fintype V] [Fintype E] :=
  (Fintype.card V + Fintype.card E) * (b.dim - 1) + 1

variable {m : ℕ} (a : Fin m → K) (π : L →ₗ[K] K)

def coeffProj (i : Fin m) : K := π (aeval b.gen (Lagrange.basis univ a i))

theorem interpolate (x : V → L) (y : E → L) (hm : need b V E ≤ m)
    (hinj : Function.Injective a) :
    π ((∏ i, x i) * ∏ j, y j) =
      ∑ z, coeffProj b a π z * (∏ i, eval (a z) (lift b (x i))) *
        ∏ j, eval (a z) (lift b (y j)) := by
  let f := (∏ i, lift b (x i)) * ∏ j, lift b (y j)
  have hd : f.degree < (univ : Finset (Fin m)).card := by
    refine degree_le_natDegree.trans_lt ?_
    have ht : f.natDegree ≤
        Fintype.card V * (b.dim-1) + Fintype.card E * (b.dim-1) :=
      natDegree_mul_le.trans (Nat.add_le_add (prod_deg b x) (prod_deg b y))
    rw [card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt ht (by simpa [need,add_mul] using hm))
  have he : aeval b.gen f = (∏ i, x i) * ∏ j, y j := by
    simp only [f,map_mul,map_prod,lift_eq]
  rw [← he,Lagrange.eq_interpolate hinj.injOn hd,Lagrange.interpolate_apply,map_sum,map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_mul,aeval_C,← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [f,Polynomial.eval_mul,Polynomial.eval_prod,coeffProj]
  ring

theorem lift_le (h : ∀ i x, v (b.basis.coord i x) ≤ w x)
    (t : K) (ht : v t ≤ 1) (x : L) :
    v (eval t (lift b x)) ≤ w x := by
  simp only [lift,eval_finsetSum,Polynomial.eval_mul,eval_C,eval_pow,eval_X]
  apply v.map_sum_le
  intro i _
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le ht)).trans (h i x)

theorem coeffProj_le (hφ : ∀ x,w (algebraMap K L x) = v x) (hb : w b.gen ≤ 1)
    (hπ : ∀ x, v (π x) ≤ w x) (ha : ∀ i,v (a i) ≤ 1)
    (hd : ∀ i j, i ≠ j → v (a i-a j) = 1) (i : Fin m) :
    v (coeffProj b a π i) ≤ 1 := by
  refine (hπ _).trans ?_
  rw [Lagrange.basis,map_prod,map_prod]
  apply Finset.prod_le_one
  intro j hj
  rw [Lagrange.basisDivisor,map_mul,aeval_C,map_sub,aeval_X,aeval_C,map_mul,hφ,map_inv₀,
    hd i j (mem_erase.mp hj).1.symm,inv_one,one_mul]
  exact w.map_sub_le hb ((hφ _).trans_le (ha j))

#print axioms interpolate
#print axioms coeffProj_le
end
end SmithGauge.Descent
