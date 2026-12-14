import SmithReductionModel

/-! A single exceptional element works for every support at the given
widths, and therefore for every real score system simultaneously. -/
namespace SmithGauge.Reduction
open Finset
open scoped nonZeroDivisors
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (F : (∀ x,Q x) → R)

omit [DecidableEq V] in
theorem uniform :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : R →+* L), φ d ≠ 0 →
      ∀ U : Tables L owner r Q, evaluate owner r U 1 = (fun a => φ (F a)) →
      ∃ T : Tables K owner r Q, evaluate owner r T 1 = (fun a => algebraMap R K (F a)) ∧
        ∀ i j, U i j = 0 → T i j = 0 := by
  classical
  choose d hn h using uniform_one K owner r F
  refine ⟨∏ Z,d Z,prod_ne_zero_iff.mpr (fun Z _ => hn Z),?_⟩
  intro L hL φ hp U he
  let Z : Set (Addresses owner r Q) := {u | U u.1 u.2 = 0}
  rw [map_prod] at hp
  obtain ⟨T,ht,hz⟩ := h Z L φ (prod_ne_zero_iff.mp hp Z (mem_univ _))
    ⟨U,he,fun _ _ hu => hu⟩
  exact ⟨T,ht,fun i j hu => hz i j hu⟩

omit [DecidableEq V] in
theorem bounded (N : E → ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : R →+* L), φ d ≠ 0 →
      ∀ s : E → ℕ, (∀ e, s e ≤ N e) →
      ∀ U : Tables L owner s Q, evaluate owner s U 1 = (fun a => φ (F a)) →
      ∃ T : Tables K owner s Q, evaluate owner s T 1 = (fun a => algebraMap R K (F a)) ∧
        ∀ i j, U i j = 0 → T i j = 0 := by
  choose d hn h using fun t : ∀ e, Fin (N e+1) => uniform K owner (fun e => (t e).val) F
  refine ⟨∏ t,d t,prod_ne_zero_iff.mpr (fun t _ => hn t),?_⟩
  intro L hL φ hp s hs U he
  rw [map_prod] at hp
  let t := fun e => (⟨s e,Nat.lt_succ_iff.mpr (hs e)⟩ : Fin (N e+1))
  exact h t L φ (prod_ne_zero_iff.mp hp t (mem_univ _)) U he

theorem costs (N : E → ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : R →+* L), φ d ≠ 0 →
      ∀ s : E → ℕ, (∀ e, s e ≤ N e) →
      ∀ U : Tables L owner s Q, evaluate owner s U 1 = (fun a => φ (F a)) →
      ∀ (z : Scores s) (m : V → ℝ), Covered owner s U z m →
      ∀ w, dualCost s w z m ∈ supportValues owner w (fun a => algebraMap R K (F a)) := by
  obtain ⟨d,hd,h⟩ := bounded K owner F N
  refine ⟨d,hd,?_⟩
  intro L hL φ hp s hs U he z m hc w
  obtain ⟨T,ht,hz⟩ := h L φ hp s hs U he
  exact ⟨s,T,z,m,ht,fun i j hj => hc i j (fun hh => hj (hz i j hh)),rfl⟩

#print axioms uniform
#print axioms bounded
#print axioms costs

end
end SmithGauge.Reduction
