import SmithRealize
import SmithUltraClosed

/-! Intrinsic real infima on nonzero physical tensors. Comparison over
finite stages allows all tables and all internal dimensions at each stage. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

open Ultra

variable (F : (∀ x, Q x) → K)

def treeInf := sInf (allValues v owner p F)

theorem TreeIncidence.realize_inf (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) :
    ∃ (s : E → ℕ) (S : Tables K owner s Q) (N : Bonds K s),
      evaluate owner s S N = F ∧ FullCuts owner s S N ∧
        treeInf v owner p F = orbitInf v owner s p S N := by
  obtain ⟨s,S,N,he,hf⟩ := h.minimal v owner F i hi
  refine ⟨s,S,N,he,hf,?_⟩
  subst F
  exact FullCuts.all_inf v owner s p S N hf hp i hi

theorem TreeIncidence.lower (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) :
    Real.log (v (F i)) ≤ treeInf v owner p F := by
  obtain ⟨s,S,N,he,_⟩ := h.minimal v owner F i hi
  apply le_csInf (show (allValues v owner p F).Nonempty from ⟨_,s,S,N,he,rfl⟩)
  rintro _ ⟨t,U,B,rfl,rfl⟩
  exact evaluate_le_cost v owner t p U B hp i hi 1

theorem treeInf_le_cost (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) (he : evaluate owner r T M = F) :
    treeInf v owner p F ≤ cost v owner r p T M 1 := by
  apply csInf_le _ (show cost v owner r p T M 1 ∈ allValues v owner p F from ⟨r,T,M,he,rfl⟩)
  refine ⟨Real.log (v (F i)),?_⟩
  rintro _ ⟨t,U,B,rfl,rfl⟩
  exact evaluate_le_cost v owner t p U B hp i hi 1

theorem TreeIncidence.attain (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (hi : F i ≠ 0) :
    IsLeast (allValues (norm v) owner p (fun x => emb v (F x))) (treeInf v owner p F) := by
  obtain ⟨s,S,N,he,hf⟩ := h.minimal v owner F i hi
  subst F
  exact FullCuts.all_minimum v owner s p S N hf hp i hi

variable {L : Type} [Field L] (w : Valuation L ℝ≥0)

theorem FullCuts.all_map (φ : K →+* L) (h : FullCuts owner r T M)
    (hp : ∀ e, 0 < p e) (i : ∀ x, Q x) (hi : F i ≠ 0) (he : evaluate owner r T M = F) :
    treeInf w owner p (fun x => φ (F x)) =
      orbitInf w owner r p (mapTables φ owner r T) (mapBonds φ r M) := by
  subst F
  have hz : evaluate owner r (mapTables φ owner r T) (mapBonds φ r M) =
      fun x => φ (evaluate owner r T M x) := funext (map_evaluate owner r T M φ)
  rw [← hz]
  apply FullCuts.all_inf w owner r p _ _ (FullCuts.map owner r T M h φ) hp i
  rw [hz]
  exact (map_ne_zero_iff _ φ.injective).mpr hi

variable [Algebra K L]

def treeStages :=
  ⨅ B : FiniteStage K L, treeInf (w.comap (algebraMap B.val L)) owner p
    (fun x => algebraMap K B.val (F x))

theorem TreeIncidence.stages [Algebra.IsAlgebraic K L] (h : TreeIncidence owner)
    (hp : ∀ e, 0 < p e) (i : ∀ x, Q x) (hi : F i ≠ 0) :
    treeInf w owner p (fun x => algebraMap K L (F x)) = treeStages owner p F w := by
  obtain ⟨s,S,N,he,hf⟩ := h.minimal (w.comap (algebraMap K L)) owner F i hi
  rw [FullCuts.all_map owner s p S N F w (algebraMap K L) hf hp i hi he,
    orbitInf_stages owner s p S N w hp i (by rw [he]; exact hi)]
  apply iInf_congr
  intro B
  exact (FullCuts.all_map owner s p S N F (w.comap (algebraMap B.val L))
    (algebraMap K B.val) hf hp i hi he).symm

end
end SmithGauge
