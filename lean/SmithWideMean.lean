import SmithSkewTree

/-! Convex combination of the tests in which the central bond and
one other bond have the same probabilities. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

def Star (p : L → Law Bit) (o : L) :=
  (p o).w 0 = ∑ j ∈ univ.erase o, (p j).w 0

theorem bit_total (r : Law Bit) : r.w 0 + r.w 1 = 1 := by
  simpa only [Fin.sum_univ_two] using r.total

theorem bit_mean (r : Law Bit) (u : Bit → ℝ) :
    r.mean u = u 1 + r.w 0 * (u 0-u 1) := by
  rw [Law.mean,Fin.sum_univ_two]
  linear_combination u 1 * bit_total r

theorem mean (hp : Star p o) (ho : 0 < (p o).w 0)
    (u : L → Bit → ℝ) {b : ℝ} (hb : ∀ j, o ≠ j →
      b ≤ (p o).mean (u o) + (p o).mean (u j) + ∑ i ∈ rest o j, u i 1) :
    b ≤ ∑ l, (p l).mean (u l) := by
  let base := (p o).mean (u o) + ∑ i ∈ univ.erase o,u i 1
  have he (j) (hj : j ∈ univ.erase o) :
      (p j).w 0 * (b-base) ≤ (p o).w 0 * ((p j).w 0 * (u j 0 - u j 1)) := by
    have hh := hb j (mem_erase.mp hj).1.symm
    rw [bit_mean (p o) (u j)] at hh
    unfold base
    rw [← add_sum_erase _ (fun i => u i 1) hj]
    unfold rest at hh
    convert mul_le_mul_of_nonneg_left (show b - ((p o).mean (u o) +
      (u j 1 + ∑ i ∈ (univ.erase o).erase j,u i 1)) ≤
      (p o).w 0 * (u j 0-u j 1) by linarith only [hh]) ((p j).nn 0) using 1
    ring
  have ha := sum_le_sum he
  unfold Star at hp
  rw [← Finset.sum_mul,← hp,← Finset.mul_sum] at ha
  have ht := le_of_mul_le_mul_left ha ho
  rw [← add_sum_erase _ (fun l => (p l).mean (u l)) (mem_univ o)]
  have he' : (∑ l ∈ univ.erase o, (p l).mean (u l)) =
      (∑ l ∈ univ.erase o, u l 1) + ∑ l ∈ univ.erase o,(p l).w 0 * (u l 0 - u l 1) := by
    simp_rw [bit_mean,sum_add_distrib]
  rw [he']
  unfold base at ht
  linarith only [ht]

#print axioms mean
end
end SmithMixed.Flag.Joint.Wide
