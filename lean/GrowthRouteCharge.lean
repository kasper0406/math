import GrowthRouteDirect

/-! A most negative checksum coordinate absorbs the interpolation charge. -/
namespace GrowthRoute.Mixed
open Finset
open GrowthRoute.Digits (Coord Free radix encode encode_sum encode_inj slot)
noncomputable section

variable {q d b : ℕ} [NeZero d]

def v (x y : Free q d) (l : Coord q) : ℤ :=
  ((encode x l).val : ℤ) - (encode y l).val

def mask (c : Coord q) (x : Free q d) : Finset (Free q d) :=
  univ.filter fun y => v x y c < 0 ∧ ∀ l, v x y c ≤ v x y l

def base (c : Coord q) (a : Free q d) (l : Coord q) : ℤ :=
  if l = c then 20*((q:ℤ)+1)^2 * radix q d else 2*(radix q d : ℤ) + slot c 0 0 a l

def charge (c : Coord q) (a x y : Free q d) : ℤ :=
  ∑ l, (v x y l ^ 2 + (base c a l + 1) * v x y l)


theorem v_sum (x y : Free q d) : ∑ l, v x y l = 0 := by
  simp only [v,sum_sub_distrib,← Nat.cast_sum,encode_sum,sub_self]

theorem v_bound (x y : Free q d) (l : Coord q) : |v x y l| ≤ radix q d := by
  unfold v
  apply abs_le.mpr
  omega

theorem mask_directed : Directed (mask (q:=q) (d:=d)) := by
  intro x y he
  obtain ⟨c,_,hc⟩ := exists_min_image univ (v x y) ⟨0,mem_univ _⟩
  refine ⟨c,mem_filter.mpr ⟨mem_univ _,?_,fun l => hc l (mem_univ _)⟩⟩
  by_contra! h
  apply he
  apply encode_inj
  funext l
  have ha (j : Coord q) : 0 ≤ v x y j := h.trans (hc j (mem_univ _))
  have hs := single_le_sum (f:=v x y) (fun j _ => ha j) (mem_univ l)
  rw [v_sum] at hs
  have hz := le_antisymm hs (ha l)
  unfold v at hz
  exact Fin.ext (by omega)

theorem v_min {x y : Free q d} {c : Coord q} (hy : y ∈ mask c x) (l : Coord q) :
    |v x y l| ≤ ((q:ℤ)+1) * -v x y c := by
  obtain ⟨hc,hm⟩ := (mem_filter.mp hy).2
  have hs := single_le_sum (f:=fun i => v x y i - v x y c)
    (fun i _ => sub_nonneg.mpr (hm i)) (mem_univ l)
  simp only [sum_sub_distrib,v_sum,sum_const,card_univ,Coord,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hs
  have ht := le_mul_of_one_le_left (show 0 ≤ -v x y c by omega) (show (1:ℤ) ≤ q+1 by omega)
  apply abs_le.mpr
  have := hm l
  constructor <;> linarith

private theorem piece (E u w : ℤ) (hu : |u| ≤ E) (hw : |w| ≤ 4*E) :
    |u^2 + w*u| ≤ 5*E*|u| := by
  rw [sq,← add_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le u w).trans (by omega)) (abs_nonneg _)

/-- The central linear bias is strictly larger than all the other
charges. This scalar step also ensures the charge fits four spare digits. -/
private theorem combine (Q E h B S : ℤ) (hq : 1 ≤ Q) (he : 1 ≤ E)
    (hh : 0 < h) (hh' : h ≤ E) (hb : 100*Q^2*E ≤ B)
    (hs : |S| ≤ (Q-1) * (5*E*(Q*h))) :
    0 ≤ -((-h)^2 + (20*Q^2*E + 1)*(-h) + S) ∧
        -((-h)^2 + (20*Q^2*E + 1)*(-h) + S) < (2*B)^2 := by
  have he' : E ≤ Q^2*E := le_mul_of_one_le_left (by omega) (by nlinarith)
  have heh := mul_le_mul_of_nonneg_right he' hh.le
  have hh2 := mul_le_mul_of_nonneg_right hh' hh.le
  have hs' : |S| ≤ 5*(Q^2*E)*h := by
    refine hs.trans ?_
    have hq' : 0 < Q := by omega
    nlinarith [show 0 ≤ E*Q*h by positivity]
  rw [mul_assoc] at hb
  have hB : 0 < B := by omega
  have hB' := mul_le_mul_of_nonneg_right hb hh.le
  have hB'' := mul_le_mul_of_nonneg_left (show h ≤ B by omega) hB.le
  have h0 := mul_le_mul_of_nonneg_right he hh.le
  obtain ⟨hl,hu⟩ := abs_le.mp hs'
  constructor <;> nlinarith

theorem charge_bound (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (c : Coord q) (a x y : Free q d) (hy : y ∈ mask c x) :
    0 ≤ -charge c a x y ∧ -charge c a x y < (2*(b:ℤ))^2 := by
  have hd := NeZero.pos d
  have he := Digits.fits q d
  have hc : v x y c < 0 := (mem_filter.mp hy).2.1
  have hl := (abs_le.mp (v_bound x y c)).1
  have ht (i : Fin q) : |v x y (c.succAbove i)^2 +
      (base c a (c.succAbove i) + 1) * v x y (c.succAbove i)| ≤
      5*(radix q d : ℤ)*(((q:ℤ)+1)* -v x y c) := by
    refine (piece _ _ _ (v_bound _ _ _) ?_).trans
      (mul_le_mul_of_nonneg_left (v_min hy _) (by positivity))
    simp only [base,c.succAbove_ne,↓reduceIte,Digits.side]
    apply abs_le.mpr
    omega
  unfold charge
  rw [Fin.sum_univ_succAbove _ c,show base c a c = 20*((q:ℤ)+1)^2*radix q d by simp [base]]
  have hs := (abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul univ _ _ (fun i _ => ht i))
  have hr := combine ((q:ℤ)+1) (radix q d) (-v x y c) b _
    (by omega) (by omega) (by omega) (by omega) hb
    (by simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul,add_sub_cancel_right] using hs)
  simpa only [neg_neg] using hr

#print axioms mask_directed
#print axioms charge_bound
end
end GrowthRoute.Mixed
