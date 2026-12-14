import SmithRootEntropy

/-! Equal lengths give the entropy of 1/3. A quadratic stage achieves
the infimum over all finite stages in equal characteristic two. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section


open Real
variable {K : Type} [Field K] [CharP K 2] (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hv : DenseLengths v)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)


omit [CharP K 2] in
include hv hl in
theorem equal_W (d : ℝ) (hd : 0 < d) :
    treePrice v own (funVal (0:K)) (fun _ => d) l =
      ↑(3 * d * binary (1/3)) := by
  obtain ⟨c,hc,he⟩ := score_max (fun _ => d) (fun _ => hd)
  have h : Fit (fun _ => d/d) (1/2) := by
    refine ⟨fun _ => div_pos hd hd, by norm_num, by norm_num, ?_⟩
    norm_num [L,odds,div_self hd.ne',Fin.sum_univ_succ]
  have hq : score (fun _ => d) (optimal h) = d * objective (fun _ => d/d) (1/2) := by
    rw [← dual_sum (u := fun _ => d) (fun _ => hd) hd (optimal h)]
    exact sum_congr rfl fun i _ => congrArg (d * ·) (binary_eq h i)
  rw [he K v hv l hl,hc.unique (greatest (u := fun _ => d) (fun _ => hd) hd h),← hq]
  congr 1
  norm_num [score,optimal,L,odds,div_self hd.ne',Fin.sum_univ_succ]
  ring

theorem third : 3 * binary (1/3) = 3 * log 3 - 2 * log 2 := by
  unfold binary
  rw [show (1:ℝ)-1/3=2/3 by norm_num,log_div (by norm_num) (by norm_num),
    log_div one_ne_zero (by norm_num),log_one]
  ring

include hv hl in
theorem equal_power (hs : ∀ t : Residue v, t^2 ≠ residue v s) (d : ℝ) (hd : 0 < d) (n : ℕ) :
    treePrice v own (copies (funVal (s:K)) (n+1)) (fun _ => d) l =
      ↑(d * ((n:ℝ) * (3 * log 3 - 2 * log 2) + 3 * log 2)) := by
  rw [all_powers v s hv _ l (fun _ => hd) hl,
    single_price v s hs _ l (fun _ => hd) hl,equal_W v hv l hl d hd,
    ← WithBot.coe_nsmul,← WithBot.coe_add,nsmul_eq_mul,←third]
  congr 1
  simp [L]
  ring


open Polynomial IntermediateField
variable {B : Type} [Field B] [Algebra K B] [Algebra.IsAlgebraic K B]
    (w : Valuation B ℝ≥0) (hφ : ∀ x, w (algebraMap K B x) = v x)

include hv hφ in
theorem quadratic_exact (hs : ∀ t : Residue v, t^2 ≠ residue v s) (z : B)
    (hz : z^2 = algebraMap K B (s : K)) :
    ∃ F : FiniteStage K B, Module.finrank K F.val = 2 ∧
      ∀ a : L → ℝ, (∀ i, 0 < a i) →
        treeInf (w.comap (algebraMap F.val B)) own a (fun x => algebraMap K F.val (funVal (s : K) x)) =
          treeStages own a (funVal (s : K)) w := by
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
      have hr : y^2 = (s : K) := (algebraMap K B).injective (by rw [map_pow,hy]; exact hz)
      have hy' : v y ≤ 1 := by
        have hk : v (y^2) ≤ 1 := hr ▸ s.property
        rw [map_pow] at hk
        exact le_of_not_gt fun h => hk.not_gt (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0))
      let y' : v.valuationSubring := ⟨y,hy'⟩
      have hy'' : y'^2 = s := Subtype.ext hr
      apply hs (residue v y')
      unfold residue
      rw [← map_pow,hy'']
    let : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hi
    have hpos : 0 < Module.finrank K K⟮z⟯ := Module.finrank_pos
    change Module.finrank K K⟮z⟯ = 2
    omega
  · let t : F.val := ⟨z,mem_adjoin_simple_self K z⟩
    have hw (x : K) : w.comap (algebraMap F.val B) (algebraMap K F.val x) = v x := by
      change w (algebraMap F.val B (algebraMap K F.val x)) = _
      rw [← IsScalarTower.algebraMap_apply,hφ]
    obtain ⟨r,h⟩ := exists_fit a ha
    rw [stages_inf v s hv h w hφ z hz]
    refine extension_inf v s hv h _ _ hw t ?_
    apply (algebraMap F.val B).injective
    rw [map_pow,← IsScalarTower.algebraMap_apply]
    exact hz

#print axioms quadratic_exact
#print axioms equal_W
#print axioms equal_power
end
end SmithGauge.InseparableStar.Root
