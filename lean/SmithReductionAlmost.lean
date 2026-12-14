import SmithReductionPrime

/-! All algebraic tensors have geometrically constant finite-place
prices outside finitely many rational primes. The exceptional set is
independent of the weights, temperature, embedding and valued overfield. -/
namespace SmithGauge.Reduction
open Finset Matrix IsLocalRing
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (X : (∀ x,Q x) → K)

theorem almost_all (h : TreeIncidence owner) (i : ∀ x,Q x) (hi : X i ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, p.Prime → ¬p ∣ D →
      ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (ψ : K →+* L),
        v (p : L) < 1 → DenseLengths v →
        ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
          treePrice v owner (fun x => ψ (X x)) w l = ↑(supportInf owner w X) := by
  classical
  let R := Algebra.adjoin ℤ (Set.range X)
  let F : (∀ x,Q x) → R := fun x => ⟨X x,Algebra.subset_adjoin (Set.mem_range_self x)⟩
  let : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)⟩
  let : Algebra.IsAlgebraic R K := Algebra.IsAlgebraic.extendScalars (R := ℤ) (Int.cast_injective (α := R))
  have hf : F i ≠ 0 := fun hh => hi (congrArg (fun x : R => (x : K)) hh)
  obtain ⟨d,hd,hg⟩ := good K owner F h i hf
  obtain ⟨D,hD,ha⟩ := finite_inputs (insert (d.val)⁻¹ (univ.image X))
  refine ⟨D,hD,?_⟩
  intro p hp hpd L hL v ψ hv hl
  have ha' := ha p hp hpd L v ψ hv
  have hr : ∀ a : R, v (ψ (algebraMap R K a)) ≤ 1 := by
    intro a
    change v (ψ a.val) ≤ 1
    refine Algebra.adjoin_induction (p := fun x _ => v (ψ x) ≤ 1) ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨x,rfl⟩
      exact ha' _ (mem_insert_of_mem (mem_image_of_mem X (mem_univ x)))
    · intro z
      simpa using int_le v z
    · intro x y _ _ hx hy
      rw [map_add]
      exact (v.map_add _ _).trans (max_le hx hy)
    · intro x y _ _ hx hy
      rw [map_mul,map_mul]
      exact mul_le_one' hx hy
  have hu : v (ψ d.val) = 1 := by
    have hu := ha' d.val⁻¹ (mem_insert_self _ _)
    have hz : d.val ≠ 0 := fun hh => hd (Subtype.ext hh)
    have hc : v (ψ d.val) * v (ψ d.val⁻¹) = 1 := by
      rw [← map_mul,← map_mul,mul_inv_cancel₀ hz,map_one,map_one]
    exact le_antisymm (hr d) (hc.symm.le.trans (mul_le_of_le_one_right bot_le hu))
  exact hg L v ψ hr hu hl

#print axioms almost_all

end
end SmithGauge.Reduction
