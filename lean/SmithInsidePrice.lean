import SmithInsideWeights

/-! Charge both separated terms against one dual objective. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

private theorem mix_bound {a b c t X Y P Q R S E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hP : a*X = t*b) (hR : (1-a)*Y = (1-t)*c)
    (ha : a = t*b + (1-t)*(1-c))
    (h1 : b*P + (1-b)*Q ≤ E) (h2 : c*R + (1-c)*S ≤ E) :
    a * (X*P + (1-X)*S) + (1-a) * (Y*R + (1-Y)*Q) ≤ E := by
  calc
    _ = t*(b*P+(1-b)*Q)+(1-t)*(c*R+(1-c)*S) := by
      linear_combination (P-S)*hP + (R-Q)*hR + (S-Q)*ha
    _ ≤ t*E+(1-t)*E := add_le_add (mul_le_mul_of_nonneg_left h1 ht)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht'))
    _ = E := by ring

theorem price_bound {X Y P Q R S E : L → ℝ} (ha : 0 < (p o).w 0)
    (hu : (p o).w 0 < (p o).w 1) (hm : ∀ l, (p l).w 0 ≤ (p o).w 0)
    (hx : ∀ l, 0 ≤ X l ∧ X l ≤ 1) (hxy : Y o = 1-X o)
    (hc : ∀ l, l ≠ o → X l = chanceX ((p o).w 0) ((p l).w 0) ∧
        Y l = chanceY ((p o).w 0) ((p l).w 0))
    (h1 : ∀ l, (p l).w 0*P l + (p l).w 1*Q l ≤ E l)
    (h2 : ∀ l, (if l=o then (p l).w 1 else (p l).w 0)*R l +
        (if l=o then (p l).w 0 else (p l).w 1)*S l ≤ E l) :
    (p o).w 0 * (∑ l, (X l * P l + (1-X l)*S l)) +
    (1-(p o).w 0) * (∑ l, (Y l * R l + (1-Y l)*Q l)) ≤ ∑ l, E l := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have h0 : (p o).w 0 < 1 - (p o).w 0 := by linarith only [Wide.bit_total (p o),hu]
  have hw (j) : (p j).w 1 = 1-(p j).w 0 := by linarith only [Wide.bit_total (p j)]
  have he := h1 l
  have hf := h2 l
  rw [hw] at he
  by_cases hl : l=o
  · subst l
    rw [ite_eq_left rfl,ite_eq_left rfl,hw] at hf
    apply mix_bound (c:=1-(p o).w 0) (hx o).1 (hx o).2 _ _ _ he
    · simpa using hf
    · ring
    · rw [hxy]; ring
    ring
  rw [ite_eq_right hl,ite_eq_right hl,hw] at hf
  obtain ⟨h,h',_,_,_,_,hA,hX,hY⟩ := tilt ha h0 ((p l).nn 0) (hm l)
  rw [(hc l hl).1,(hc l hl).2]
  exact mix_bound h h' hX hY hA he hf

#print axioms price_bound
end
end SmithMixed.Flag.Joint.Inside
