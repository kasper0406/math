import SmithOverlapEval

/-! The center is the nonsplit binary cubic from Barez, Proposition 9.1.
The leaf tables are identity matrices with passive row labels. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

theorem tables_map (φ : R →+* S) (s : R) (x : V) (i : Slot (phys x) (Width own dim x)) :
    φ (tables s x i) = tables (φ s) x i := by
  cases x
  · simp [tables,center,map_sum,apply_ite φ,amps]
  simp [tables,apply_ite φ]

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem reduce (s : v.valuationSubring) (x : V) :
    residueTable v (tables s x) =
      tables (IsLocalRing.residue v.valuationSubring s) x :=
  funext (tables_map _ _ _)

theorem cast (s : v.valuationSubring) :
    ambient v own dim (tables s) = tables (s : K) :=
  funext fun x => funext (tables_map v.valuationSubring.subtype s x)

abbrev law (_ : L) := uniform D

theorem leaf (s : Residue v) (e : L) :
    Balanced v (tables s (some e)) (fun _ => uniform D) := by
  intro U hU z b hb
  let : Unique (Ends own (some e)) := ⟨⟨tip e⟩,tip_eq⟩
  rw [Fintype.sum_unique]
  refine ((uniform D).mean_mono (g := fun _ => b) ?_).trans_eq ((uniform D).mean_const b)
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

theorem central_act (s : K) (U : ∀ i, Gauge K (Width own dim none i)) (x : L → D) :
    act U (tables s none) (0,fun h => x (middle.symm h)) =
      SmithMixed.act form (SmithMixed.Flag.Inseparable.coeff s) (fun l => (U (middle l)).val) x := by
  unfold act SmithMixed.act
  simp only [tables,center,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [← Equiv.prod_comp middle,mul_comm]
  rfl

theorem central (s : Residue v) (hs : ∀ t : Residue v, t^2 ≠ s) :
    Balanced v (tables s none) (fun _ => uniform D) := by
  intro U hU z b hb
  rw [← Equiv.sum_comp middle]
  let w := fun i : L => z (middle i)
  have hh := SmithMixed.Flag.Inseparable.single s hs (fun l => (U (middle l)).val)
    (fun l => (hU (middle l)).1) (fun i j => -w i j) (-b) (by
      intro _ x hx
      rw [sum_neg_distrib,neg_le_neg_iff]
      have ht := hb (0,fun h => x (middle.symm h)) ((central_act s U x).trans_ne hx)
      rw [← Equiv.sum_comp middle] at ht
      exact ht)
  rw [neg_mean,neg_le_neg_iff] at hh
  exact hh

#print axioms leaf
#print axioms central
end
end SmithGauge.InseparableStar
