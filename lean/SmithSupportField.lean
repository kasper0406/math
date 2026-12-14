import SmithSupportInf
import Mathlib.RingTheory.Nullstellensatz

/-! Specializing a finite contraction preserves the prescribed physical
tensor and can only delete nonzero local coefficients. This suffices for
descent of all the real scores at once. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

open MvPolynomial
variable {K L : Type} [Field K] [Field L]

theorem specialize [IsAlgClosed K] [Algebra K L] {I : Type} [Finite I] (x : I → L) :
    ∃ y : I → K, ∀ P : MvPolynomial I K, aeval x P = 0 → aeval y P = 0 := by
  obtain ⟨J,hJ,hk⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top
    (aeval x : MvPolynomial I K →ₐ[K] L))
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨y,fun P hp => (mem_vanishingIdeal_singleton_iff _ _).mp ?_⟩
  rw [← hy]
  exact hk (RingHom.mem_ker.mpr hp)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (w : E → ℝ) (F : (∀ x,Q x) → K)

abbrev Addresses (Q : V → Type) := Σ x, Slot (Q x) (Width owner r x)

def expression (K : Type) [Field K] (a : ∀ x,Q x) : MvPolynomial (Addresses owner r Q) K :=
  ∑ σ : Label r, (∏ x, X ⟨x,(a x,fun h => σ h.val)⟩) *
    ∏ e, C ((1 : Bonds K r) e (σ (e,false)) (σ (e,true)))

omit [DecidableEq V] [∀ x,Fintype (Q x)] in
theorem plug [Algebra K L] (a : ∀ x,Q x) (x : Addresses owner r Q → L) :
    aeval x (expression owner r K a) =
      SmithGauge.evaluate owner r (fun i j => x ⟨i,j⟩) 1 a := by
  simp [expression,SmithGauge.evaluate,Matrix.one_apply]

omit [DecidableEq V] in
theorem descend [IsAlgClosed K] [Algebra K L] (U : Tables L owner r Q)
    (hu : SmithGauge.evaluate owner r U 1 = fun a => algebraMap K L (F a)) :
    ∃ T : Tables K owner r Q, SmithGauge.evaluate owner r T 1 = F ∧
      ∀ i j, U i j = 0 → T i j = 0 := by
  let x : Addresses owner r Q → L := fun s => U s.1 s.2
  obtain ⟨y,hy⟩ := specialize (K:=K) x
  refine ⟨fun i j => y ⟨i,j⟩,funext fun a => ?_,fun i j h => ?_⟩
  · have hh := hy (expression owner r K a - C (F a))
    rw [map_sub,map_sub,plug,plug,aeval_C,aeval_C] at hh
    exact sub_eq_zero.mp (hh (sub_eq_zero.mpr (congrFun hu a)))
  · simpa only [aeval_X] using hy (X ⟨i,j⟩) (by rw [aeval_X]; exact h)

#print axioms descend

omit [∀ x,Fintype (Q x)] in
theorem support_map (φ : K →+* L) : supportValues owner w F ⊆
    supportValues owner w (fun x => φ (F x)) := by
  rintro u ⟨s,S,z,m,he,hc,rfl⟩
  refine ⟨s,mapTables φ owner s S,z,m,?_,?_,rfl⟩
  · have hb : mapBonds φ s (1 : Bonds K s) = 1 := by
      funext e
      simp only [mapBonds,Pi.one_apply]
      ext i j : 1
      simp [Matrix.one_apply]
    rw [← hb]
    funext x
    rw [← he]
    exact map_evaluate owner s S 1 φ x
  · intro i j hj
    exact hc i j (fun hu => hj (by simp [mapTables,hu]))

theorem support_same [IsAlgClosed K] (φ : K →+* L) :
    supportValues owner w (fun x => φ (F x)) = supportValues owner w F := by
  let : Algebra K L := φ.toAlgebra
  refine Set.Subset.antisymm ?_ (support_map owner w F φ)
  rintro u ⟨s,U,z,m,he,hc,rfl⟩
  obtain ⟨T,ht,hu⟩ := descend owner s F U he
  exact ⟨s,T,z,m,ht,fun i j hj => hc i j (fun hh => hj (hu i j hh)),rfl⟩

theorem TreeIncidence.geometric_price [IsAlgClosed K] (h : TreeIncidence owner)
    (φ : K →+* L) (v : Valuation L ℝ≥0) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0)
    (hm : ∀ j, v (φ (F j)) ≤ v (φ (F i))) (l : ℝ) (hl : 0 < l) :
    treePrice v owner (fun x => φ (F x)) w l ≤
      ↑(supportInf owner w F + l * Real.log (v (φ (F i)))) := by
  have hh := h.support_price v owner w (fun x => φ (F x)) hv hw i
    ((map_ne_zero_iff φ φ.injective).mpr hi) hm l hl
  unfold supportInf at *
  rwa [support_same owner w F φ] at hh

#print axioms support_same
#print axioms TreeIncidence.geometric_price


end
end SmithGauge
