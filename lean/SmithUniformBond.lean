import SmithFlagRepeatProduct
import SmithResidueSite
import SmithProduct

/-! Relate the residue-site certificate to the support test for a passive
family. In the grouped product, a single arbitrary invertible matrix acts
on each paired active coordinate. The physical indices remain passive. -/
namespace SmithGauge
open Price Matrix Finset SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {m n : ℕ}

def joinLaw (p : Law (Fin m)) (q : Law (Fin n)) : Law (Fin (m*n)) :=
  (p.prod q).map finProdFinEquiv

theorem joinLaw_apply (p : Law (Fin m)) (q : Law (Fin n)) (x : Fin m × Fin n) :
    (joinLaw p q).w (finProdFinEquiv x) = p.w x.1 * q.w x.2 := by
  classical
  simp [joinLaw,Law.map,Law.prod]

variable {K L P Q : Type} [Field K] [Fintype L] [DecidableEq L] {r s : L → ℕ}
    (v : Valuation K ℝ≥0)

def siteChart (r : L → ℕ) : Chart (∀ l, Fin (r l)) (fun l => Fin (r l)) where
  ix l x := x l
  c _ := 0

def siteFamily (T : Slot P r → Residue v) (i : P) (y : ∀ l, Fin (r l)) := T (i,y)

variable {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}

theorem site_act (G : ∀ l, Gauge (Residue v) (r l)) (x : Slot P r) :
    SmithMixed.act (siteChart r) (siteFamily v T x.1) (fun l => (G l).val) x.2 =
      act G T x := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq L] in
theorem neg_mean {A : L → Type} [∀ l, Fintype (A l)] (p : ∀ l, Law (A l))
    (z : ∀ l, A l → ℝ) :
    (∑ l, (p l).mean (fun i => -z l i)) = -(∑ l, (p l).mean (z l)) := by
  simp [Law.mean,sum_neg_distrib]

theorem balanced_passive (hp : ∀ l i j, (p l).w i = (p l).w j) (ht : Balanced v T p) :
    Passive (fun _ => siteChart r) (siteFamily v T) p := by
  intro M hd z b hb
  let G : ∀ l, Gauge (Residue v) (r l) := fun l =>
    ⟨M l,(M l)⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd l)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd l))⟩
  have ha (l : L) : SmithMixed.Adapted (p l) (G l).val :=
    ⟨hd l,fun i j _ => (hp l i j).le⟩
  rw [← neg_le_neg_iff,← neg_mean]
  refine ht G ha _ _ ?_
  intro x hx
  rw [sum_neg_distrib,neg_le_neg_iff]
  exact hb x.1 x.2 (by rw [← site_act v G x] at hx; exact hx)

def pairedMove (G : ∀ l, Gauge (Residue v) (r l * s l)) (l : L) :
    Matrix (Fin (r l) × Fin (s l)) (Fin (r l) × Fin (s l)) (Residue v) :=
  (G l).val.submatrix finProdFinEquiv finProdFinEquiv

theorem paired_act (G : ∀ l, Gauge (Residue v) (r l * s l)) (j : P × Q)
    (x : ∀ l, Fin (r l) × Fin (s l)) :
    SmithMixed.act ((siteChart r).prod (siteChart s))
      (fun e => siteFamily v T j.1 e.1 * siteFamily v U j.2 e.2)
      (pairedMove v G) x =
    act G (joinTable r s T U) (j,fun l => finProdFinEquiv (x l)) := by
  symm
  unfold act SmithMixed.act
  apply Fintype.sum_equiv (splitLabels r s)
  intro y
  simp only [joinTable,pairedMove,siteFamily,siteChart,Chart.prod,submatrix_apply,splitLabels,
    Equiv.coe_fn_mk,Prod.mk.eta,Equiv.apply_symm_apply]
  rw [mul_comm]

theorem balanced_of_paired (h :
    ∀ M : ∀ l, Matrix (Fin (r l) × Fin (s l)) (Fin (r l) × Fin (s l)) (Residue v),
    (∀ l, SmithMixed.Adapted ((p l).prod (q l)) (M l)) →
    ∀ (z : ∀ l, Fin (r l) × Fin (s l) → ℝ) (b : ℝ),
      (∀ (j : P × Q) x,
        SmithMixed.act ((siteChart r).prod (siteChart s))
          (fun e => siteFamily v T j.1 e.1 * siteFamily v U j.2 e.2) M x ≠ 0 →
          b ≤ ∑ l, z l (x l)) →
      b ≤ ∑ l, ((p l).prod (q l)).mean (z l)) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  intro G ha z b hb
  have hd (l : L) : SmithMixed.Adapted ((p l).prod (q l)) (pairedMove v G l) := by
    refine ⟨?_,fun i j hij => ?_⟩
    · rw [pairedMove,det_submatrix_equiv_self]
      exact (ha l).1
    · have hle := (ha l).2 (finProdFinEquiv i) (finProdFinEquiv j) hij
      rw [joinLaw_apply,joinLaw_apply] at hle
      exact hle
  let w := fun l (i : Fin (r l) × Fin (s l)) => z l (finProdFinEquiv i)
  have he := h (pairedMove v G) hd (fun l i => -w l i) (-b) (by
    intro j x hx
    rw [paired_act v G j x] at hx
    rw [sum_neg_distrib,neg_le_neg_iff]
    exact hb (j,fun l => finProdFinEquiv (x l)) hx)
  rw [neg_mean,neg_le_neg_iff] at he
  simpa only [joinLaw,Law.mean_map] using he

theorem balanced_join_uniform [Fintype P] [Fintype Q] (hprod : UniformProduct (Residue v) L)
    (hp : ∀ l i j, (p l).w i = (p l).w j) (hq : ∀ l i j, (q l).w i = (q l).w j)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  have h := hprod P Q _ _ _ _ _ _ _ _ p q hp hq
    (balanced_passive v hp ht) (balanced_passive v hq hu)
  exact balanced_of_paired v (fun M hm => h M (fun l => (hm l).1))

#print axioms balanced_passive
#print axioms paired_act
#print axioms balanced_of_paired
#print axioms balanced_join_uniform
end
end SmithGauge
