import SmithInsideTree

/-! The polygon inequalities control all tests by reducing to the
two smallest differences in dual costs. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit}

theorem minimum_pair (h : ∀ l, (p l).w 0 ≤ r.w 0)
    (ht : ∑ l, (p l).w 0 = 2*r.w 0) (hp : 0 < r.w 0)
    (u : L → ℝ) :
    ∃ o j, o ≠ j ∧ r.w 0 * (u o + u j) ≤ ∑ l, (p l).w 0 * u l := by
  have hn : (univ : Finset L).Nonempty :=
    nonempty_of_sum_ne_zero (show ∑ l, (p l).w 0 ≠ 0 from by rw [ht]; positivity)
  obtain ⟨o,ho,hmin⟩ := exists_min_image univ u hn
  rw [← add_sum_erase _ (fun l => (p l).w 0) ho] at ht
  have hs : (univ.erase o).Nonempty :=
    nonempty_of_sum_ne_zero (show ∑ l ∈ univ.erase o, (p l).w 0 ≠ 0 from by
      linarith only [ht,h o,hp])
  obtain ⟨j,hj,hmin'⟩ := exists_min_image _ u hs
  refine ⟨o,j,(mem_erase.mp hj).1.symm,?_⟩
  have hm := sum_le_sum (s:=univ.erase o) fun l hl =>
    mul_le_mul_of_nonneg_left (hmin' l hl) ((p l).nn 0)
  rw [← Finset.sum_mul] at hm
  rw [← add_sum_erase _ (fun l => (p l).w 0 * u l) ho]
  linarith only [hm,mul_nonneg (sub_nonneg.mpr (h o)) (sub_nonneg.mpr (hmin j (mem_univ _))),
    congrArg (fun z => z * u j) ht]

theorem pair_mean (h : ∀ l, (p l).w 0 ≤ r.w 0)
    (ht : ∑ l, (p l).w 0 = 2*r.w 0) (hp : 0 < r.w 0)
    (u : L → Bit → ℝ) {b : ℝ} (hb : ∀ o j, o ≠ j →
      b ≤ r.mean (u o) + r.mean (u j) + ∑ i ∈ rest o j, u i 1) :
    b ≤ ∑ l, (p l).mean (u l) := by
  obtain ⟨o,j,hj,he⟩ := minimum_pair h ht hp (fun i => u i 0 - u i 1)
  have hh := hb o j hj
  rw [bit_mean,bit_mean] at hh
  simp_rw [bit_mean,sum_add_distrib]
  rw [sum_rest hj (fun i => u i 1)]
  linarith only [he,hh]

#print axioms minimum_pair
#print axioms pair_mean
end
end SmithMixed.Flag.Joint.Inside
