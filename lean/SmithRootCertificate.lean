import SmithRootBalance

/-! The W center is oblique, so its optimality proof also
tensorizes with arbitrary certified stars. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {a : L → ℝ} {r : ℝ} (h : Fit a r)

theorem any_leaf (p : Price.Law D) (s : Residue v) (e : L) :
    Balanced v (tables s (some e)) (fun _ => p) := by
  intro U hU z b hb
  let : Unique (Ends own (some e)) := ⟨⟨tip e⟩,tip_eq⟩
  rw [Fintype.sum_unique]
  refine (p.mean_mono (g := fun _ => b) ?_).trans_eq (p.mean_const b)
  intro i _
  obtain ⟨σ,hn,_⟩ := SmithMixed.pivots (hU (tip e))
  let j := σ.symm i
  have he : act U (tables s (some e)) (j,fun _ => i) = (U (tip e)).val i j := by
    unfold act
    rw [sum_eq_single (fun _ => j)]
    · rw [Fintype.prod_unique]
      simp [tables]; rfl
    · intro w _ hw
      have hh : j ≠ w (tip e) := by
        intro h
        exact hw (funext fun k => by rw [tip_eq k]; exact h.symm)
      simp [tables,hh]
    simp
  have hc : (U (tip e)).val i j ≠ 0 := by simpa [j] using hn (σ.symm i)
  have hh := hb (j,fun _ => i) (he.trans_ne hc)
  rw [Fintype.sum_unique] at hh
  exact hh


theorem ready (t : Kˣ) (ht : (v (t:K) : ℝ) = r) :
    Certified v own dim a (tables (0:v.valuationSubring)) (ratio t) (prob h) := by
  refine ⟨h.positive,fun _ _ => ?_,unit v _,gibbs v h t ht,?_⟩
  · unfold ratio; split
    · exact one_ne_zero
    exact t.ne_zero
  intro x
  rw [reduce,map_zero]
  cases x with
  | none => exact balanced v h
  | some i =>
    have he : (fun j : Ends own (some i) => prob h j.val.1) = fun _ => prob h i := by
      funext j
      rw [tip_eq j]; rfl
    rw [he]
    exact any_leaf v _ _ _

theorem oblique : ObliqueSites v (owner := own) (r := dim) (P := phys)
    (tables (0:v.valuationSubring)) := by
  intro x
  refine ⟨fun _ i => (i.val:ℝ),fun _ i j he => Fin.ext (Nat.cast_injective (R:=ℝ) he),?_⟩
  intro i y z hy hz hle
  rw [reduce,map_zero] at hy hz
  cases x with
  | none =>
    obtain ⟨j,hj⟩ := supported y hy
    obtain ⟨k,hk⟩ := supported z hz
    by_cases h : j = k
    · subst k; exact funext fun l => (hk l).trans (hj l).symm
    have hh := hle (middle j)
    change ((y (middle j)).val : ℝ) ≤ ((z (middle j)).val : ℝ) at hh
    norm_num [hj,hk,word,h] at hh
  | some e =>
    have hy' : i = y (tip e) := by_contra fun he => hy (by simp [tables,he])
    have hz' : i = z (tip e) := by_contra fun he => hz (by simp [tables,he])
    exact funext fun j => by rw [tip_eq j]; exact hz'.symm.trans hy'

#print axioms ready
#print axioms oblique
end
end SmithGauge.InseparableStar.Root
