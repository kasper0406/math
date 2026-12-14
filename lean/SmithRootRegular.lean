import SmithRootPower

/-! Regularization of the ground price gives exactly the value
after adjoining one square root, in equal characteristic two. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

open Filter Topology
variable {K : Type} [Field K] [CharP K 2] (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hv : DenseLengths v)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

variable {a : L → ℝ} {r : ℝ} (h : Fit a r)

omit [CharP K 2] in
theorem copies_ne (c : K) (n : ℕ) : copies (funVal c) n ≠ 0 := by
  intro he
  have hh := congrFun he (fun i _ => plane 1 i)
  exact (prod_ne_zero_iff.mpr (fun _ _ => nz c)) hh

include h hv in
theorem power_inf (n : ℕ) :
    treeInf v own a (copies (funVal (s:K)) (n+1)) =
      (n:ℝ) * objective a r + treeInf v own a (funVal (s:K)) := by
  have he := all_powers v s hv (fun i => (a i)⁻¹) 1
    (fun i => inv_pos.mpr (h.positive i)) one_pos n
  have hn (c : K) : funVal c ≠ 0 := fun h => nz _ (congrFun h (plane 1))
  rw [treePrice_nonzero _ _ _ _ _ (copies_ne _ _),treePrice_nonzero _ _ _ _ _ (hn _),
    treePrice_nonzero _ _ _ _ _ (hn _),← WithBot.coe_nsmul,← WithBot.coe_add,
    WithBot.coe_eq_coe] at he
  simpa only [one_div,inv_inv,one_mul,nsmul_eq_mul,W_inf v h hv] using he

include h hv in
theorem normalized_power (n : ℕ) :
    treeInf v own a (copies (funVal (s:K)) (n+1)) / ((n:ℝ)+1) =
      objective a r + (treeInf v own a (funVal (s:K)) - objective a r) / ((n:ℝ)+1) := by
  rw [power_inf v s hv h]
  field_simp
  ring

include h hv in
theorem regularized :
    Tendsto (fun n : ℕ => treeInf v own a (copies (funVal (s:K)) (n+1)) / ((n:ℝ)+1))
      atTop (𝓝 (objective a r)) := by
  let c := treeInf v own a (funVal (s:K)) - objective a r
  have he : Tendsto (fun n : ℕ => c / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  simp_rw [normalized_power v s hv h]
  simpa only [add_zero] using (tendsto_const_nhds (x := objective a r)).add he

variable {B : Type} [Field B] (w : Valuation B ℝ≥0) (φ : K →+* B)
    (hφ : ∀ x, w (φ x) = v x)

include h hv hφ in
theorem extension_inf (t : B) (ht : t^2 = φ (s:K)) :
    treeInf w own a (fun x => φ (funVal (s:K) x)) = objective a r := by
  have h' : Fit (fun i => 1 / (a i)⁻¹) r := by simpa using h
  have he := exact_extension v s hv (fun i => (a i)⁻¹) 1
    (fun i => inv_pos.mpr (h.positive i)) one_pos w φ hφ h' t ht
  have hn : (fun x => φ (funVal (s:K) x)) ≠ 0 := fun h =>
    (map_ne_zero_iff _ φ.injective).mpr (nz _) (congrFun h (plane 1))
  rw [treePrice_nonzero _ _ _ _ _ hn,WithBot.coe_eq_coe] at he
  simpa using he

variable [Algebra K B] [Algebra.IsAlgebraic K B] (hw : ∀ x, w (algebraMap K B x) = v x)

include h hv hw in
theorem stages_inf (t : B) (ht : t^2 = algebraMap K B (s:K)) :
    treeStages own a (funVal (s:K)) w = objective a r := by
  rw [← TreeIncidence.stages own a _ w tree h.positive _ (nz _)]
  exact extension_inf v s hv h w _ hw t ht

include hv hw in
theorem regularized_stages [IsAlgClosed B] (ha : ∀ i, 0 < a i) :
    Tendsto (fun n : ℕ => treeInf v own a (copies (funVal (s:K)) (n+1)) / ((n:ℝ)+1))
      atTop (𝓝 (treeStages own a (funVal (s:K)) w)) := by
  obtain ⟨r,h⟩ := exists_fit a ha
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K B (s:K)) (by decide : 0 < (2:ℕ))
  rw [stages_inf v s hv h w hw t ht]
  exact regularized v s hv h

#print axioms power_inf
#print axioms normalized_power
#print axioms regularized
#print axioms extension_inf
#print axioms stages_inf
#print axioms regularized_stages
end
end SmithGauge.InseparableStar.Root
