import GrowthPacking

/-! Integer products of node separations to the left and right of
one exterior interpolation node. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i : ℕ}

def sep (i j : ℕ) := (i-j)+(j-i)
def nodes (w d : ℕ) := Ioc w (w+d)
def rest (w d : ℕ) := insert 0 (nodes w d)

theorem before (w r : ℕ) :
    ∏ j ∈ Ioo w (w+r), sep (w+r) j = (r-1).factorial := by
  rw [← prod_range_add_one_eq_factorial]
  refine prod_bij' (fun j _ => w+r-j-1) (fun u _ => w+r-u-1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_Ioo,mem_range,sep]; intros; omega

theorem after (w r d : ℕ) :
    ∏ j ∈ Ioc (w+r) (w+d), sep (w+r) j = (d-r).factorial := by
  rw [← prod_range_add_one_eq_factorial]
  refine prod_bij' (fun j _ => j-(w+r)-1) (fun u _ => w+r+u+1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_Ioc,mem_range,sep]; intros; omega

theorem distance (w d : ℕ) :
    ∏ j ∈ nodes w d, sep w j = d.factorial := by simpa [nodes] using after w 0 d

theorem denominator (hr : 0 < r) (hd : r ≤ d) (w : ℕ) :
    ∏ j ∈ (nodes w d).erase (w+r), sep (w+r) j =
      (r-1).factorial * (d-r).factorial := by
  have he : (nodes w d).erase (w+r) = Ioo w (w+r) ∪ Ioc (w+r) (w+d) := by
    ext j
    simp only [nodes,mem_erase,mem_Ioc,mem_union,mem_Ioo]
    omega
  have hf : Disjoint (Ioo w (w+r)) (Ioc (w+r) (w+d)) := by
    rw [disjoint_left]
    simp only [mem_Ioc,mem_Ioo]
    omega
  rw [he,prod_union hf,before,after]

theorem binomial (hr : 0 < r) (hd : r ≤ d) (w : ℕ) :
    (d.choose r) * (∏ j ∈ (nodes w d).erase (w+r), sep (w+r) j) =
      ∏ j ∈ (nodes w d).erase (w+r), sep w j := by
  have he : w+r ∈ nodes w d := by simp only [nodes,mem_Ioc]; omega
  apply Nat.eq_of_mul_eq_mul_left hr
  have ha := mul_prod_erase _ (sep w) he
  rw [distance,show sep w (w+r) = r by unfold sep; omega] at ha
  rw [ha,denominator hr hd]
  have hh : r.factorial = r * (r-1).factorial := by
    cases r
    · omega
    exact Nat.factorial_succ _
  rw [← Nat.choose_mul_factorial_mul_factorial hd,hh]
  ring

#print axioms binomial
end
end GrowthPacking
