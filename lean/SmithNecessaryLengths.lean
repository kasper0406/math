import SmithNecessary
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A nontrivial divisible group of log lengths is dense. -/
namespace SmithGauge
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

def DenseLengths : Prop := DenseRange (fun u : Kˣ => Real.log (v (u : K)))

theorem dense_of_divisible (hne : v.IsNontrivial) (hv : DivisibleLengths v) :
    DenseLengths v := by
  obtain ⟨u,hu⟩ := Valuation.isNontrivial_iff_exists_unit.mp hne
  let c := Real.log (v (u : K))
  have hc : c ≠ 0 := by
    intro hz
    have h := Real.exp_log (NNReal.coe_pos.mpr (v.pos_iff.mpr u.ne_zero))
    rw [show Real.log (v (u : K)) = 0 from hz,Real.exp_zero] at h
    exact hu (NNReal.eq h.symm)
  let S := Set.range (fun x : Kˣ => Real.log (v (x : K)))
  intro y
  have hd : ∀ s : ℝ, s * c ∈ closure S := by
    intro s
    refine Rat.denseRange_cast.induction_on (p := fun t => t * c ∈ closure S) s
      (isClosed_closure.preimage (continuous_id.mul continuous_const)) ?_
    intro q
    obtain ⟨b,hb⟩ := rat_time v hv (fun _ : Fin 1 => u) q
    exact subset_closure (show (q : ℝ) * c ∈ S from ⟨b 0,hb 0⟩)
  simpa only [div_mul_cancel₀ y hc] using hd (y / c)

theorem dense_of_algClosed [IsAlgClosed K] (hne : v.IsNontrivial) :
    DenseLengths v :=
  dense_of_divisible v hne (divisible_of_roots v (fun x _ hn =>
    IsAlgClosed.exists_pow_nat_eq x hn))

theorem dense_simultaneous {L : Type} (r : L → ℕ) (hv : DenseLengths v) :
    DenseRange (fun c : ∀ l, Fin (r l) → Kˣ =>
      fun l i => Real.log (v (c l i : K))) := by
  have h (l : L) : DenseRange (fun c : Fin (r l) → Kˣ =>
      fun i => Real.log (v (c i : K))) :=
    DenseRange.piMap (f := fun _ : Fin (r l) => fun u : Kˣ =>
      Real.log (v (u : K))) (fun _ => hv)
  exact DenseRange.piMap (f := fun l => fun c : Fin (r l) → Kˣ =>
    fun i => Real.log (v (c i : K))) h

#print axioms dense_of_divisible
#print axioms dense_of_algClosed
#print axioms dense_simultaneous
end
end SmithGauge
