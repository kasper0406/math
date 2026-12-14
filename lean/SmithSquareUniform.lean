import SmithSquareBridge
import SmithDescentComplete
import SmithDescentBound

/-! One additive bound for a finite extension and all physical dimensions. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)


include hφ h hp in
theorem uniform [FiniteDimensional K L] (hv : v.IsNontrivial) :
    ∃ C : ℝ, ∀ {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
      (i : ∀ x,Q x), F i ≠ 0 →
      treeInf v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) + C := by
  obtain ⟨x,hx,hx'⟩ := hv.exists_val_nontrivial
  have hn : ∃ t, t ≠ 0 ∧ v t ≠ 1 :=
    ⟨x,by rintro rfl; exact hx (map_zero v),hx'⟩
  let := lies v w hφ
  let := good v hn
  let := alg v w
  let := normed v w
  let := (degree v w hn).1
  let := h.inhabited
  obtain ⟨R⟩ := Descent.complete (V:=V) (E:=E) (lifted v) (lifted w)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨R.tax p,?_⟩
  intro Q _ F i hi
  rw [completion owner v (lifted v) (eta v) (lift_eta v) (image v) F h p hp i hi,
    completion owner w (lifted w) (eta w) (lift_eta w) (image w) _ h p hp i
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi)]
  simp_rw [commute v w]
  exact R.bound owner p h hp _ i ((map_ne_zero_iff _ (eta v).injective).mpr hi)

#print axioms uniform

end
end SmithGauge.Square
