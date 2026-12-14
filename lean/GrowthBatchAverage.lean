import GrowthBatchSign

/-! Averaging over cyclic shifts of the outer products. The scalar
bound depends on the sum of their costs, even for very unequal costs. -/
namespace GrowthBatch
open Finset
noncomputable section

variable {α : Type} [Fintype α]

private theorem tangent (x H a : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ H) (ha : 0 ≤ a) :
    3*x*H^2*a^2 ≤ 2*H^3*a^3+x^3 := by
  have he := mul_nonneg (sq_nonneg (x-H*a)) (show 0 ≤ x+2*H*a by positivity)
  linarith only [he]

private theorem moment (p d : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (H x : ℝ) (hh : 0 ≤ H) (hx : 0 ≤ x)
    (hH : ∑ i, p i = H^2) (hX : ∑ i, p i * (d i)^2 = x^2) :
    x^3 ≤ H * ∑ i, p i * (d i)^3 := by
  rcases hh.eq_or_lt with he|hg
  · subst H
    have hz (i) : p i = 0 := by
      exact le_antisymm ((single_le_sum (f:=p) (fun j _ => hp j) (mem_univ i)).trans
        (by simpa using hH.le)) (hp i)
    simp [hz] at hX
    have hx' : x = 0 := by nlinarith
    simp [hx']
  have hw := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (tangent x H (d i) hx hg.le (hd i)) (hp i))
  have hm (i) : p i * (3*x*H^2*(d i)^2) = 3*x*H^2*(p i*(d i)^2) := by ring
  have hn (i) : p i * (2*H^3*(d i)^3+x^3) = 2*H^3*(p i*(d i)^3) + x^3*p i := by ring
  simp only [hm,hn,sum_add_distrib,← mul_sum,hH,hX] at hw
  apply le_of_mul_le_mul_left _ (show 0 < 2*H^2 by positivity)
  linarith only [hw]

theorem shifts [AddGroup α] (p d r : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ r i)
    (H : ℝ) (hh : 0 ≤ H) (hH : ∑ i, p i = H^2)
    (hX : ∀ a, ∑ i, p i * (d (a+i))^2 = (r a)^2) :
    ∑ a, (r a)^3 ≤ H^3 * ∑ a, (d a)^3 := by
  calc
    _ ≤ ∑ a, H * ∑ i, p i * (d (a+i))^3 :=
      sum_le_sum fun a _ => moment p (fun i => d (a+i)) hp (fun _ => hd _) H _ hh (hr a) hH (hX a)
    _ = _ := by
      have ht (i) : ∑ a, (d (a+i))^3 = ∑ a, (d a)^3 :=
        Equiv.sum_comp (Equiv.addRight i) (fun a => (d a)^3)
      rw [← mul_sum,sum_comm]
      simp only [← mul_sum,ht,← sum_mul,hH]
      ring

private theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*(x*(y*z)) ≤ x^3+y^3+z^3 := by
  have he := mul_nonneg (show 0 ≤ x+y+z by positivity)
    (show 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 by positivity)
  linarith only [he]

private theorem vanishes (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) (H D : ℝ)
    (h : ∑ i, (x i)^3 ≤ H^3*D) (he : 0 = H) (i : α) : x i = 0 := by
  have hu := (single_le_sum (f:=fun i => (x i)^3)
    (fun j _ => pow_nonneg (hx j) _) (mem_univ i)).trans h
  subst H
  simp only [zero_pow (show 3 ≠ 0 by decide), zero_mul] at hu
  by_contra hn
  exact (not_lt.mpr hu) (pow_pos (lt_of_le_of_ne (hx i) (Ne.symm hn)) _)

theorem product (x y z : α → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (X Y Z D : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (ha : ∑ a, (x a)^3 ≤ X^3 * D) (hb : ∑ a, (y a)^3 ≤ Y^3 * D)
    (hc : ∑ a, (z a)^3 ≤ Z^3 * D) :
    (∑ a, x a * (y a * z a)) ≤ X * (Y * Z) * D := by
  rcases hX.eq_or_lt with h|hX
  · simp [vanishes x hx X D ha h,← h]
  rcases hY.eq_or_lt with h|hY
  · simp [vanishes y hy Y D hb h,← h]
  rcases hZ.eq_or_lt with h|hZ
  · simp [vanishes z hz Z D hc h,← h]
  have hu (i) : 3*(X*Y*Z)^2 * (x i * (y i * z i)) ≤
      (Y*Z)^3 * (x i)^3 + (X*Z)^3 * (y i)^3 + (X*Y)^3 * (z i)^3 := by
    have := amgm (Y*Z*x i) (X*Z*y i) (X*Y*z i)
      (mul_nonneg (by positivity) (hx _)) (mul_nonneg (by positivity) (hy _))
      (mul_nonneg (by positivity) (hz _))
    linarith only [this]
  have hw := sum_le_sum (s:=univ) (fun i _ => hu i)
  simp only [sum_add_distrib,← mul_sum] at hw
  apply le_of_mul_le_mul_left _ (show 0 < 3*(X*Y*Z)^2 by positivity)
  exact hw.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left hb (by positivity)))
    (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring))
#print axioms shifts
#print axioms product
end
end GrowthBatch
