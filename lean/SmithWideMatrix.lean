import SmithWideRows

/-! A binary matrix family supports matching equal-biased laws if
one matrix is invertible and a heavy corner survives in the strict case. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

variable {X : I → Bit → Bit → K} {r : Law Bit}

def Square (X : I → Bit → Bit → K) (i : I) := Matrix.of (X i)

theorem weight_test (ho : r.w 0 ≤ r.w 1) (u v : Bit → ℝ) (b : ℝ)
    (h1 : 2*b ≤ u 0+v 0+u 1+v 1)
    (h2 : r.w 0 < r.w 1 → b ≤ u 1+v 1) :
    b ≤ r.mean u + r.mean v := by
  rw [Law.mean,Law.mean,Fin.sum_univ_two,Fin.sum_univ_two]
  have h3 : 0 ≤ (r.w 1-r.w 0) * (u 1+v 1-b) := by
    rcases ho.eq_or_lt with he|hl
    · simp [he]
    exact mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (h2 hl))
  linarith only [h3,mul_le_mul_of_nonneg_left h1 (r.nn 0),
    congrArg (fun z => z*b) (bit_total r)]

theorem stable (ho : r.w 0 ≤ r.w 1) (hi : ∃ i,(Square X i).det ≠ 0)
    (hh : r.w 0 < r.w 1 → ∃ j, X j 1 1 ≠ 0) : Stable X r r := by
  intro M N hm hn u v b hb
  have he (i a c) :
      value (X i) M N a c = (M * Square X i * Nᵀ) a c := by
    simp [value,Matrix.mul_apply,Square,mul_comm]
  apply weight_test ho
  · obtain ⟨i,hi⟩ := hi
    have hd : (M * Square X i * Nᵀ).det ≠ 0 := by
      rw [det_mul,det_mul,det_transpose]
      exact mul_ne_zero (mul_ne_zero hm.1 hi) hn.1
    rw [det_fin_two,← he,← he,← he,← he] at hd
    by_cases h : value (X i) M N 0 0 * value (X i) M N 1 1 = 0
    · rw [h,zero_sub,neg_ne_zero] at hd
      obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hd
      linarith only [hb i _ _ hl,hb i _ _ hr]
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
    linarith only [hb i _ _ hl,hb i _ _ hr]
  intro hl
  obtain ⟨j,hj⟩ := hh hl
  have hd (G : Mat K) (h : Adapted r G) : G 1 0 = 0 ∧ G 1 1 ≠ 0 := by
    have hz : G 1 0 = 0 := by
      by_contra he
      exact hl.not_ge (h.2 _ _ he)
    have h' := h.1
    rw [det_fin_two,hz,mul_zero,sub_zero] at h'
    exact ⟨hz,(mul_ne_zero_iff.mp h').2⟩
  apply hb j 1 1
  obtain ⟨hm0,hm1⟩ := hd M hm
  obtain ⟨hn0,hn1⟩ := hd N hn
  simp [value,Fin.sum_univ_two,hm0,hn0,hm1,hn1,hj]

theorem single_det {X : Unit → Bit → Bit → K}
    (h : ∀ v : Bit → K, v ≠ 0 → ∃ (i : Unit) (b : Bit), v 0 * X i 0 b + v 1 * X i 1 b ≠ 0) :
    (Square X ()).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,h0,h1⟩ := Skew.kernel (f:=fun i => X () i 0) (g:=fun i => X () i 1)
    (by simpa [det_fin_two,Square,mul_comm] using hz)
  obtain ⟨i,b,hb⟩ := h v hv
  cases i
  apply hb
  rw [mul_comm (v 0),mul_comm (v 1)]
  fin_cases b
  · exact h0
  exact h1

#print axioms stable
#print axioms single_det
end
end SmithMixed.Flag.Joint.Wide
