import SmithOverlapDrop

/-! A quadratic stage already lowers the single-copy value for all
positive choices of the parameters. The lower value over all stages
need not be attained at this particular stage. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

open Polynomial IntermediateField
variable {K B : Type} [Field K] [Field B] (v : Valuation K ℝ≥0)
    (w : Valuation B ℝ≥0) (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

include hs hu hl in
theorem single_price :
    treePrice v own (funVal (s : K)) u l = ↑(∑ i, u i * Real.log 2) := by
  have hn : funVal (s : K) ≠ 0 := fun h => nz _ (congrFun h (plane 1))
  rw [treePrice_nonzero _ _ _ _ _ hn,single_inf v s hs _ (fun i => div_pos hl (hu i)),mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := hu i
  field_simp

variable [CharP (Residue v) 2]

include hs hu hl in
theorem drop_price_iff (φ : K →+* B) (hφ : ∀ x, w (φ x) = v x) (hv : DenseLengths v) :
    treePrice w own (fun x => φ (funVal (s : K) x)) u l <
      treePrice v own (funVal (s : K)) u l ↔
      ∃ t : Residue w, t^2 = residue w (mapRing v w φ hφ s) := by
  have hn : funVal (s : K) ≠ 0 := fun h => nz _ (congrFun h (plane 1))
  have hm : (fun x => φ (funVal (s : K) x)) ≠ 0 :=
    fun h => (map_ne_zero_iff _ φ.injective).mpr (nz _) (congrFun h (plane 1))
  rw [treePrice_nonzero _ _ _ _ _ hm,treePrice_nonzero _ _ _ _ _ hn,WithBot.coe_lt_coe,
    mul_lt_mul_iff_right₀ hl]
  exact drop_iff v w φ hφ s hs _ (fun i => div_pos hl (hu i)) hv

variable [Algebra K B] (hφ : ∀ x, w (algebraMap K B x) = v x)

include hs hφ in
theorem quadratic_stage (hv : DenseLengths v) (z : B) (hz : z^2 = algebraMap K B (s : K)) :
    ∃ F : FiniteStage K B, Module.finrank K F.val = 2 ∧
      ∀ a : L → ℝ, (∀ i, 0 < a i) →
        treeInf (w.comap (algebraMap F.val B)) own a (fun x => algebraMap K F.val (funVal (s : K) x)) <
          treeInf v own a (funVal (s : K)) := by
  have hm := monic_X_pow_sub_C (s : K) (by decide : (2 : ℕ) ≠ 0)
  have he : aeval z (X^2 - C (s : K)) = 0 := by simp [hz]
  have hi : IsIntegral K z := ⟨_,hm,he⟩
  let F : FiniteStage K B := ⟨K⟮z⟯,adjoin.finiteDimensional hi⟩
  refine ⟨F,?_,fun a ha => ?_⟩
  · have hf : Module.finrank K K⟮z⟯ ≤ 2 := by
      rw [adjoin.finrank hi]
      exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K z hm.ne_zero he)).trans_eq
        natDegree_X_pow_sub_C
    have hg : Module.finrank K K⟮z⟯ ≠ 1 := by
      intro h
      obtain ⟨y,hy⟩ := mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
      have hr : y^2 = (RingHom.id K) (s : K) :=
        (algebraMap K B).injective (by rw [map_pow,hy]; exact hz)
      exact (lt_irrefl _) (drop_of_root v v (RingHom.id K) (fun _ => rfl)
        s hs (fun _ => 1) (fun _ => one_pos) hv y hr)
    let : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hi
    have hpos : 0 < Module.finrank K K⟮z⟯ := Module.finrank_pos
    change Module.finrank K K⟮z⟯ = 2
    omega
  · let t : F.val := ⟨z,mem_adjoin_simple_self K z⟩
    have hw (x : K) : w.comap (algebraMap F.val B) (algebraMap K F.val x) = v x := by
      change w (algebraMap F.val B (algebraMap K F.val x)) = _
      rw [← IsScalarTower.algebraMap_apply,hφ]
    refine drop_of_root v _ _ hw s hs a ha hv t ?_
    apply (algebraMap F.val B).injective
    rw [map_pow,← IsScalarTower.algebraMap_apply]
    exact hz

include hs hφ in
theorem stages [Algebra.IsAlgebraic K B] [IsAlgClosed B] (hv : DenseLengths v)
    (a : L → ℝ) (ha : ∀ i, 0 < a i) :
    treeStages own a (funVal (s : K)) w < treeInf v own a (funVal (s : K)) := by
  rw [← TreeIncidence.stages own a _ w tree ha _ (nz _)]
  exact drop_closed v w _ hφ s hs a ha hv

#print axioms single_price
#print axioms drop_price_iff
#print axioms quadratic_stage
#print axioms stages
end
end SmithGauge.InseparableStar
