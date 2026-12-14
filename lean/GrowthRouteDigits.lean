import GrowthRouteBatch
import Mathlib.NumberTheory.SumFourSquares

/-! Digit witnesses for a tensor product of the shared-leg Fourier substitutions.
The auxiliary four digits have twice the main radix. -/
namespace GrowthRoute.Digits
open Finset
noncomputable section

abbrev Coord (q : ℕ) := Fin (q+1)
abbrev Code (q d : ℕ) := Coord q → Fin d
abbrev Free (q d : ℕ) := Fin q → Fin d
abbrev Word (q b : ℕ) := (Coord q → Fin b) × (Fin 4 → Fin (2*b))

variable {q d b : ℕ} [NeZero b]

def digit (b : ℕ) [NeZero b] (z : ℤ) : Fin b :=
  if h : 0 ≤ z ∧ z < b then ⟨z.toNat,by omega⟩ else 0

theorem read_digit (z : ℤ) (hz : 0 ≤ z ∧ z < b) : ((digit b z).val : ℤ) = z := by
  simp [digit,hz]

def filler : ℤ → Fin 4 → Fin (2*b) := fun z i =>
  digit _ (Classical.choose (show ∃ r : Fin 4 → ℕ, ∑ j, (r j)^2 = z.toNat by
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares z.toNat
    exact ⟨![a,b,c,d],by simpa [Fin.sum_univ_four] using h⟩) i)

theorem filler_sq (z : ℤ) (hz : 0 ≤ z ∧ z < (2*(b:ℤ))^2) :
    (∑ i, ((filler (b:=b) z i).val : ℤ)^2) = z := by
  unfold filler
  generalize_proofs _ hp
  let r := Classical.choose hp
  have he : ∑ i, (r i)^2 = z.toNat := Classical.choose_spec hp
  have hi (i : Fin 4) : ((digit (2*b) (r i)).val : ℤ) = r i := by
    apply read_digit
    have hi' := single_le_sum (f := fun j => (r j)^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [he] at hi'
    have hz' : z.toNat < (2*b)^2 := by
      have ha := hz.2
      rw [← Int.toNat_of_nonneg hz.1] at ha
      exact_mod_cast ha
    have hf : r i < 2*b := by nlinarith
    omega
  change (∑ i, ((digit (2*b) (r i)).val : ℤ)^2) = z
  simp_rw [hi]
  rw [← Int.toNat_of_nonneg hz.1]
  exact_mod_cast he

def slot (c : Coord q) (m e : ℤ) (a : Free q d) : Coord q → ℤ :=
  Fin.insertNth (α := fun _ => ℤ) c m (fun i => e + (a i).val)

@[simp] theorem center (c : Coord q) (m e : ℤ) (a : Free q d) :
    slot c m e a c = m := Fin.insertNth_apply_same _ _ _

@[simp] theorem side (c : Coord q) (m e : ℤ) (a : Free q d) (i : Fin q) :
    slot c m e a (c.succAbove i) = e + (a i).val := Fin.insertNth_apply_succAbove _ _ _ _

def offset (b : ℕ) (c : Coord q) (x y : Code q d) (l : Coord q) : ℤ :=
  2 * ((x l).val - (y l).val : ℤ) - if l = c then 2*(b:ℤ) else 0

def tag (c : Coord q) (x : Code q d) : Finset (Code q d) :=
  univ.filter fun y => y c < x c

theorem covers : Covers (tag (q:=q) (d:=d)) := by
  intro x y he
  obtain ⟨c,hc⟩ : ∃ c, x c ≠ y c := Function.ne_iff.mp he
  exact ⟨c,by simpa [tag] using (lt_or_gt_of_ne hc.symm)⟩

def charge (b : ℕ) (c : Coord q) (a j : Free q d) (x y : Code q d) (l : Coord q) : ℤ :=
  let h := slot c (b-1:ℤ) 0 a l
  (slot c 0 0 j l - h)^2 + 2*h*offset b c x y l

omit [NeZero b] in
theorem scale (hb : 100*((q:ℤ)+1)*d ≤ b) : (100:ℤ)*d ≤ b := by
  nlinarith [Int.natCast_nonneg q,Int.natCast_nonneg d]

variable [NeZero d]

omit [NeZero b] in
theorem charge_bound (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a j : Free q d)
    (x y : Code q d) :
    0 ≤ -(∑ l, charge b c a j x y l) ∧ -(∑ l, charge b c a j x y l) < (2*(b:ℤ))^2 := by
  have hd : (1:ℤ) ≤ d := by have := NeZero.pos d; omega
  have hb' := scale hb
  have hs : |∑ i, charge b c a j x y (c.succAbove i)| ≤ (q:ℤ) * (5*d^2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht (i : Fin q) : |charge b c a j x y (c.succAbove i)| ≤ (5:ℤ)*d^2 := by
      simp only [charge,side,zero_add,offset,c.succAbove_ne, ↓reduceIte,sub_zero]
      set A := ((a i).val : ℤ)
      set J := ((j i).val : ℤ)
      set X := ((x (c.succAbove i)).val : ℤ)
      set Y := ((y (c.succAbove i)).val : ℤ)
      have ha : 0 ≤ A ∧ A ≤ d := by unfold A; omega
      have hj : 0 ≤ J ∧ J ≤ d := by unfold J; omega
      have hx : 0 ≤ X ∧ X ≤ d := by unfold X; omega
      have hy : 0 ≤ Y ∧ Y ≤ d := by unfold Y; omega
      have hh : (J-A)^2 ≤ (d:ℤ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (d:ℤ) - (J-A) by omega)
          (show 0 ≤ (d:ℤ) + (J-A) by omega)]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_le_mul ha.2 hx.2 hx.1 (Int.natCast_nonneg _),
        mul_le_mul ha.2 hy.2 hy.1 (Int.natCast_nonneg _)]
    simpa using sum_le_card_nsmul univ _ _ (fun i _ => ht i)
  rw [Fin.sum_univ_succAbove _ c] at *
  simp only [charge,center,offset, ↓reduceIte] at *
  have ht : (q:ℤ) * (5*d^2) ≤ b*(d:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg d),
      mul_nonneg (Int.natCast_nonneg q) (sq_nonneg (d:ℤ))]
  have hh : (1:ℤ) ≤ b := by omega
  have hx : 0 ≤ ((x c).val:ℤ) ∧ ((x c).val:ℤ) ≤ d := by omega
  have hy : 0 ≤ ((y c).val:ℤ) ∧ ((y c).val:ℤ) ≤ d := by omega
  have hxy := abs_le.mp hs
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb' (Int.natCast_nonneg b),
    mul_le_mul_of_nonneg_left hx.2 (Int.natCast_nonneg b),
    mul_le_mul_of_nonneg_left hy.2 (Int.natCast_nonneg b)]
end
end GrowthRoute.Digits
