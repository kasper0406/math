import SmithUniformOptimal
import Mathlib.LinearAlgebra.Matrix.Block

/-! Any two optimal witnesses with the same weights determine the same flag.
In particular that flag is fixed by all automorphisms of the data. -/
namespace SmithMixed.Flag.Optimal
open Price Matrix Finset
noncomputable section

variable {L K E I : Type} [Fintype L] {A : L → Type} [∀ l, Fintype (A l)]
    [∀ l, DecidableEq (A l)] [Field K] [Fintype E]
    {t : I → Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {b m : ℝ} {M N : Moves K A} {z : Weights A}

theorem Least.agree (h : Least t c p b m M z) (hn : Feasible t c p b m N z)
    (hu : ∀ l i j, (p l).w i = (p l).w j) :
    ∀ l, (N l * (M l)⁻¹).BlockTriangular (fun i => -z l i) := by
  classical
  let D := fun l => N l * (M l)⁻¹
  have ha (l : L) : Adapted (p l) (D l) := by
    refine ⟨?_,fun i j _ => (hu l i j).le⟩
    rw [show D l = _ from rfl,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (hn.1 l) (inv_ne_zero (h.1.1 l))
  choose R σ hs hr hd hupp using fun l => split (ha l) (z l) (fun i => -z l i)
    (fun i j hh => ((hu l i j).not_lt hh).elim)
  have hr' (l : L) : (R l).det ≠ 0 := by
    have hh := hd l
    rw [det_mul] at hh
    exact (mul_ne_zero_iff.mp hh).1
  have hrn (l : L) : (R l * N l).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (hr' l) (hn.1 l)
  have hN : Least t c p b m N z := ⟨hn,h.2⟩
  have hz : Feasible t c p b m (fun l => R l * N l) z := by
    refine ⟨hrn,h.1.2.1,fun j => ?_⟩
    have H := test_change (h.1.2.2 j)
      (N := fun l => R l * D l) (w := z) (fun l i k hh => neg_le_neg_iff.mp (hupp l i k hh))
    simpa only [score,D,mul_assoc,fun l => nonsing_inv_mul (M l)
      (isUnit_iff_ne_zero.mpr (h.1.1 l)),Matrix.mul_one] using H
  have he := rigid (hN.transform R σ hs hr hrn) hz
    (by exact le_of_eq (sum_congr rfl fun l _ =>
      (Equiv.sum_comp (σ l) (fun i => (z l i)^2)).symm))
  intro l
  let : Invertible (R l) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (hr' l))
  have h1 : (R l).BlockTriangular (fun i => -z l i) := by
    intro i j hlt
    by_contra hne
    have hh := hr l i j hne
    have eq : z l (σ l i) = z l i := congrFun (congrFun he l) i
    exact hlt.not_ge (neg_le_neg (hh.trans_eq eq))
  have h2 : (R l * D l).BlockTriangular (fun i => -z l i) :=
    fun i j hlt => by by_contra hne; exact hlt.not_ge (hupp l i j hne)
  simpa only [← mul_assoc,inv_mul_of_invertible,Matrix.one_mul] using
    (blockTriangular_inv_of_blockTriangular h1).mul h2

#print axioms Least.agree
end
end SmithMixed.Flag.Optimal
