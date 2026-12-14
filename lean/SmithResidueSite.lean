import SmithResidue

/-! The vertex contribution from a balanced reduction. Physical labels
are passive and are allowed to contribute different supports. -/
namespace SmithGauge
open Matrix IsLocalRing Finset SmithMixed
open scoped NNReal
noncomputable section

variable {K L P : Type} [Field K] [Fintype L] [DecidableEq L] {r : L → ℕ}
    (v : Valuation K ℝ≥0)

def lawCost {n : ℕ} (p : Price.Law (Fin n)) (a : Fin n → Kˣ) :=
  p.mean (SmithEndpoints.delta v (coeff a))

def castTable (T : Slot P r → v.valuationSubring) : Slot P r → K :=
  fun x => (T x : K)

def residueTable (T : Slot P r → v.valuationSubring) : Slot P r → Residue v :=
  fun x => residue _ (T x)

/-- A family with a passive index, tested in every residue basis
adapted to the prescribed marginal probabilities. -/
def Balanced (T : Slot P r → Residue v) (p : ∀ l, Price.Law (Fin (r l))) : Prop :=
  ∀ U : ∀ l, Gauge (Residue v) (r l), (∀ l, Adapted (p l) (U l).val) →
    ∀ z : ∀ l, Fin (r l) → ℝ, ∀ b : ℝ,
      (∀ x, act U T x ≠ 0 → ∑ l, z l (x.2 l) ≤ b) → ∑ l, (p l).mean (z l) ≤ b

variable (T : Slot P r → v.valuationSubring)
    (U : ∀ i, Gauge v.valuationSubring (r i))

theorem reduction_act (x : Slot P r) :
    act (fun i => red v (U i)) (residueTable v T) x ≠ 0 ↔
      v (act (fun i => iso v (U i)) (castTable v T) x) = 1 := by
  let t := ∑ y : ∀ i, Fin (r i), (∏ i, (U i).val (x.2 i) (y i)) * T (x.1,y)
  have he : act (fun i => red v (U i)) (residueTable v T) x = residue _ t := by
    simp only [act,t,map_sum,map_mul,map_prod]
    rfl
  have he' : act (fun i => iso v (U i)) (castTable v T) x = v.valuationSubring.subtype t := by
    simp only [act,t,map_sum,map_mul,map_prod]
    rfl
  rw [he,he',SmithReduction.residue_ne_zero_iff]
  rfl

variable [Fintype P]
omit [DecidableEq L] in
theorem log_le_vertex (S : Slot P r → K) (x : Slot P r) (h : 0 < v (S x)) :
    Real.log (v (S x)) ≤ vertex v S := by
  classical
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => v (S y)) ⟨x,mem_univ _⟩
  have hm := hy x (mem_univ _)
  rw [vertex_of_max v S y (h.trans_le hm) (fun z => hy z (mem_univ _))]
  exact Real.log_le_log (NNReal.coe_pos.mpr h) (NNReal.coe_le_coe.mpr hm)

omit [DecidableEq L] in
theorem unit_vertex (ht : ∃ x, v (T x : K) = 1) : vertex v (castTable v T) = 0 := by
  obtain ⟨x,hx⟩ := ht
  change v (castTable v T x) = 1 at hx
  rw [vertex_of_max v _ x (by rw [hx];exact zero_lt_one) (fun y => by rw [hx];exact (T y).property),hx]
  simp

/-- After an adapted factorization, a single dual test lower bounds
the actual log maximum over the valued field. -/
theorem balanced_vertex (W : ∀ i, Gauge v.valuationSubring (r i))
    (a : ∀ i, Fin (r i) → Kˣ) (p : ∀ l, Price.Law (Fin (r l)))
    (ht : ∃ x, v (T x : K) = 1)
    (h : Balanced v (residueTable v T) p)
    (hu : ∀ l, Adapted (p l) (red v (U l)).val) :
    (∑ l, lawCost v (p l) (a l)) ≤
      vertex v (act (fun l => iso v (W l) * scale (a l) * iso v (U l)) (castTable v T)) := by
  let S := act (fun i => iso v (U i)) (castTable v T)
  have ht' : ∃ x, castTable v T x ≠ 0 := by
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,v.ne_zero_iff.mp (by rw [castTable,hx];exact one_ne_zero)⟩
  have hs : ∃ x, S x ≠ 0 := act_nonzero _ ht'
  rw [act_mul,act_mul,vertex_iso v W _ (act_nonzero (fun i => scale (a i)) hs)]
  apply h _ hu (fun l => SmithEndpoints.delta v (coeff (a l)))
  intro x hx
  have hx' : v (S x) = 1 := (reduction_act v T U x).mp hx
  have hpos (i : L) : 0 < v (coeff (a i) (x.2 i)) := v.pos_iff.mpr (a i (x.2 i)).ne_zero
  have hp := log_le_vertex v (act (fun i => scale (a i)) S) x (by
    rw [act_scale,map_mul,hx',mul_one,map_prod]
    exact prod_pos fun i _ => hpos i)
  rw [act_scale,map_mul,hx',mul_one,map_prod,NNReal.coe_prod,Real.log_prod
    (fun i _ => (NNReal.coe_pos.mpr (hpos i)).ne')] at hp
  exact hp

end
end SmithGauge
