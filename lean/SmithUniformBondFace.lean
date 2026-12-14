import SmithUniformPassiveFace

/-! Conditional product of residue-site certificates under positive
marginals and a common upper bound by the mean height on each support. -/
namespace SmithGauge
open Price Matrix Finset SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {K L P Q : Type} [Field K] [Fintype L] [DecidableEq L] {r s : L → ℕ}
    (v : Valuation K ℝ≥0)
    {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}

theorem site_balanced (ht : Balanced v T p) :
    Joint.Balanced (siteChart r) (siteFamily v T) p := by
  intro M hm
  apply SmithMixed.Flag.carries_iff.mpr
  intro z b hb
  let G : ∀ l, Gauge (Residue v) (r l) := fun l =>
    ⟨M l,(M l)⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm l).1),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hm l).1)⟩
  rw [← neg_le_neg_iff,← neg_mean]
  refine ht G hm _ _ ?_
  intro x hx
  rw [sum_neg_distrib,neg_le_neg_iff]
  apply hb x.2
  exact Joint.active.mpr ⟨x.1,by rw [← site_act v G x] at hx; exact hx⟩

theorem site_product
    (h : Joint.Balanced ((siteChart r).prod (siteChart s))
      (Joint.times (siteFamily v T) (siteFamily v U)) (paired p q)) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  apply balanced_of_paired v
  intro M hm z b hb
  refine (h M hm).test z b (fun x hx => ?_)
  obtain ⟨j,hj⟩ := Joint.active.mp hx
  exact hb j x hj

theorem balanced_join_face [Fintype P] [Fintype Q] (hprod : UniformProduct (Residue v) L)
    {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l j, 0 < (q l).w j)
    (hT : ∀ x, T x ≠ 0 → SmithMixed.height p a x.2 ≤ SmithMixed.target p a)
    (hU : ∀ x, U x ≠ 0 → SmithMixed.height q a x.2 ≤ SmithMixed.target q a)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  exact site_product v (Joint.support_product hprod hp hq ha
    (fun j e => hT (j,e)) (fun j e => hU (j,e)) (site_balanced v ht) (site_balanced v hu))

#print axioms site_balanced
#print axioms site_product
#print axioms balanced_join_face
end
end SmithGauge
