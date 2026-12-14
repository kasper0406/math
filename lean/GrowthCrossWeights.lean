import GrowthCrossBase

/-! Explicit bounds on the four interpolation weights. -/
namespace GrowthCross.Example
open GrowthExact GrowthTurn Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

def node (δ : ℝ) : Fin 4 → ℝ := ![1-δ,1+δ,2,5]
def w (δ : ℝ) := lag (node δ)
def a (t : ℝ) := L (13/4) t
def b (t : ℝ) := L (1/3) t
def q (t : ℝ) := a t * (b t)^2

variable {δ : ℝ}
structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  cap : δ ≤ 1/10

theorem node_bounds (h : Small δ) (i : Fin 4) :
    0 < node δ i ∧ node δ i ≤ 5 ∧ a (node δ i) ≠ 0 ∧ b (node δ i) ≠ 0 := by
  obtain ⟨hl,hu⟩ := h
  fin_cases i <;> norm_num [node,a,b,L] <;> constructor <;> try linarith
  all_goals repeat' constructor
  all_goals linarith

theorem node_inj (h : Small δ) : Function.Injective (node δ) := by
  obtain ⟨hl,hu⟩ := h
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [node] at he <;> linarith

theorem w_ne (h : Small δ) (i : Fin 4) : w δ i ≠ 0 :=
  lag_ne (node_inj h) (fun j => (node_bounds h j).1.ne') i

theorem w_zero (h : Small δ) : w δ 0 = 5/(δ*(4+δ)) := by
  have hd := h.pos
  have hs : (univ : Finset (Fin 4)).erase 0 = {1,2,3} := by decide
  norm_num [w,lag,hs,node]
  field_simp (disch := first | positivity | linarith | nlinarith)
  ring

theorem w_one (h : Small δ) : w δ 1 = -(5/(δ*(4-δ))) := by
  obtain ⟨hd,hc⟩ := h
  have hs : (univ : Finset (Fin 4)).erase 1 = {0,2,3} := by decide
  norm_num [w,lag,hs,node]
  field_simp (disch := first | positivity | linarith | nlinarith)
  ring

theorem w_two (h : Small δ) : w δ 2 = 5/3 := by
  obtain ⟨hd,hc⟩ := h
  have hs : (univ : Finset (Fin 4)).erase 2 = {0,1,3} := by decide
  norm_num [w,lag,hs,node]
  field_simp (disch := first | positivity | linarith | nlinarith)
  ring

theorem w_three (h : Small δ) : w δ 3 = -(2*(1-δ^2)/(3*(16-δ^2))) := by
  obtain ⟨hd,hc⟩ := h
  have hs : (univ : Finset (Fin 4)).erase 3 = {0,1,2} := by decide
  norm_num [w,lag,hs,node]
  field_simp (disch := first | positivity | linarith | nlinarith)
  ring

theorem w_zero_bound (h : Small δ) : 1 ≤ δ * w δ 0 ∧ δ * w δ 0 ≤ 2 := by
  have hd := h.pos
  have hc := h.cap
  rw [w_zero h,show δ * (5 / (δ * (4+δ))) = 5/(4+δ) by field_simp]
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem w_one_bound (h : Small δ) : 1 ≤ δ * (-w δ 1) ∧ δ * (-w δ 1) ≤ 2 := by
  have hd := h.pos
  have hc := h.cap
  have he : 0 < 4-δ := by linarith
  rw [w_one h,neg_neg,show δ * (5 / (δ * (4-δ))) = 5/(4-δ) by field_simp]
  rw [le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith

theorem w_three_bound (h : Small δ) : -1 ≤ w δ 3 ∧ w δ 3 < 0 := by
  have hd := h.pos
  have hc := h.cap
  have he : δ^2 < 1 := by nlinarith
  rw [w_three h,neg_le_neg_iff,div_le_iff₀ (by linarith),neg_lt_zero,
    div_pos_iff_of_pos_right (by linarith)]
  constructor <;> linarith

theorem w_bound (h : Small δ) (i : Fin 4) : δ * |w δ i| ≤ 2 := by
  have hd := h.pos
  have hc := h.cap
  have f := w_zero_bound h
  have g := w_one_bound h
  have j := w_three_bound h
  fin_cases i
  · change δ * |w δ 0| ≤ _
    nth_rw 1 [← abs_of_pos hd]
    rw [← abs_mul,abs_of_nonneg (zero_le_one.trans f.1)]
    exact f.2
  · change δ * |w δ 1| ≤ _
    have he : δ * w δ 1 ≤ 0 := by linarith [g.1]
    nth_rw 1 [← abs_of_pos hd]
    rw [← abs_mul,abs_of_nonpos he]
    simpa using g.2
  · change δ * |w δ 2| ≤ _
    rw [w_two h,abs_of_pos (by norm_num)]
    linarith
  · change δ * |w δ 3| ≤ _
    rw [abs_of_neg j.2]
    nlinarith [j.1]

theorem a_bound (h : Small δ) (i : Fin 4) : |a (node δ i)| ≤ 20 := by
  obtain ⟨hl,hu,_⟩ := node_bounds h i
  rw [a,L,abs_le]
  constructor <;> linarith

theorem b_bound (h : Small δ) (i : Fin 4) : |b (node δ i)| ≤ 20 := by
  obtain ⟨hl,hu,_⟩ := node_bounds h i
  rw [b,L,abs_le]
  constructor <;> linarith

theorem q_neg (h : Small δ) : q (node δ 0) < 0 ∧ q (node δ 1) < 0 := by
  have hd := h.pos
  have hc := h.cap
  constructor
  · exact mul_neg_of_neg_of_pos (by simp [a,L,node]; linarith)
      (sq_pos_of_ne_zero (node_bounds h 0).2.2.2)
  · exact mul_neg_of_neg_of_pos (by simp [a,L,node]; linarith)
      (sq_pos_of_ne_zero (node_bounds h 1).2.2.2)

theorem weighted_trace (h : Small δ) (i : Fin 4) :
    0 < w δ i * (q (node δ i) + 1) := by
  have hd := h.pos
  have hc := h.cap
  have f := w_zero_bound h
  have g := w_one_bound h
  fin_cases i
  · have he : q (node δ 0) + 1 = δ * (16 + 43*δ + 13*δ^2) / 36 := by
      simp [q,a,b,L,node]
      ring
    exact mul_pos (pos_of_mul_pos_right (zero_lt_one.trans_le f.1) hd.le)
      (he.symm ▸ (by positivity : 0 < δ * (16+43*δ+13*δ^2)/36))
  · have he : q (node δ 1) + 1 = -(δ * (16 - 43*δ + 13*δ^2) / 36) := by
      simp [q,a,b,L,node]
      ring
    have hh : 0 < 16-43*δ+13*δ^2 := by nlinarith
    change 0 < w δ 1 * (q (node δ 1)+1)
    rw [he,mul_neg,← neg_mul]
    exact mul_pos (pos_of_mul_pos_right (zero_lt_one.trans_le g.1) hd.le) (by positivity)
  · change 0 < w δ 2 * _
    rw [w_two h]
    norm_num [q,a,b,L,node]
  · exact mul_pos_of_neg_of_neg (w_three_bound h).2 (by norm_num [q,a,b,L,node])

#print axioms weighted_trace
#print axioms w_bound
end
end GrowthCross.Example
