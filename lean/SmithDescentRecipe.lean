import SmithDescentLabel

/-! A bounded formula for projecting products of extension scalars.
Any such formula suffices. The width is the number of summands,
independent of the dimensions of the physical tensor or internal bonds. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

structure Recipe {K L : Type} [Field K] [Field L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (φ : K →+* L) (V E : Type) [Fintype V] [Fintype E] where
  m : ℕ
  positive : 0 < m
  out : L →+ K
  left : ∀ x, out (φ x) = x
  f : Fin m → V → L → K
  g : Fin m → E → L → K
  split : ∀ (x : V → L) (y : E → L),
    out ((∏ i, x i) * ∏ j, y j) = ∑ z, (∏ i, f z i (x i)) * ∏ j, g z j (y j)
  α : V → ℝ
  β : E → ℝ
  tableBound : ∀ z i x, (v (f z i x) : ℝ) ≤ Real.exp (α i) * w x
  bond : ∀ z i x, (v (g z i x) : ℝ) ≤ Real.exp (β i) * w x

variable {K L V E : Type} [Field K] [Field L] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0} {φ : K →+* L}
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type}

namespace Recipe
variable (R : Recipe v w φ V E) (T : Tables L owner r Q) (d : ∀ e, Fin (r e) → L)

def tax (p : E → ℝ) := (∑ x, R.α x) + ∑ e, (R.β e + Real.log R.m / p e)

def localT (j : Fin R.m) : Tables K owner r Q := fun x z => R.f j x (T x z)

def localD (j : Fin R.m) (e : E) (i : Fin (r e)) := R.g j e (d e i)

def S := pack owner r (R.localT owner r T)
def D := bunch r (R.localD r d)

omit [DecidableEq V] [DecidableEq E] in
theorem diag (z : Fin R.m) (e : E) (i j : Fin (r e)) :
    diagonal (R.localD r d z e) i j = R.g z e (diagonal (d e) i j) := by
  have hn := R.bond z e 0
  simp at hn
  have hz : R.g z e 0 = 0 := by
    by_contra hn'
    exact hn.not_gt (NNReal.coe_pos.mpr (v.pos_iff.mpr hn'))
  by_cases he : i = j <;> simp [he,localD,hz]

theorem project (h : TreeIncidence owner) (a : ∀ x,Q x) :
    evaluate owner (fun e => r e * R.m) (R.S owner r T) (diagBonds _ (R.D r d)) a =
      R.out (evaluate owner r T (diagBonds r d) a) := by
  rw [S,D,unpack _ _ _ _ h]
  unfold evaluate
  rw [sum_comm,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [R.split]
  simp only [localT,diagBonds,R.diag]

variable [∀ x,Fintype (Q x)]

theorem site_le (x : V) (ht : ∃ i, R.S owner r T x i ≠ 0) :
    vertex v (R.S owner r T x) ≤ vertex w (T x) + R.α x := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => v (R.S owner r T x i)) ⟨i,mem_univ _⟩
  have hp := (v.pos_iff.mpr hi).trans_le (ha i (mem_univ _))
  rw [vertex_of_max v _ a hp (fun j => ha j (mem_univ _)),
    Real.log_le_iff_le_exp (NNReal.coe_pos.mpr hp),add_comm,Real.exp_add]
  unfold S pack
  apply sum_bound v _ _ (by positivity)
  intro j
  split
  · exact (R.tableBound j x _).trans (mul_le_mul_of_nonneg_left (vertex_entry w _ _) (by positivity))
  · simp only [map_zero,NNReal.coe_zero]
    positivity

end Recipe
#print axioms Recipe.project
#print axioms Recipe.site_le
end
end SmithGauge.Descent
