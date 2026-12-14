import SmithWideSingle

/-! A passive family of matrices with both joint row spans full
supports equal binary laws if the heavy corner is present whenever needed. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

variable {X : I → Bit → Bit → K} {r : Law Bit}

def Rows (X : I → Bit → Bit → K) :=
  ∀ v : Bit → K, v ≠ 0 → ∃ (i : I) (b : Bit), v 0 * X i 0 b + v 1 * X i 1 b ≠ 0

def transpose (X : I → Bit → Bit → K) (i : I) (a b : Bit) := X i b a

theorem row_live (h : Rows X) (M N : Mat K) (hm : M.det ≠ 0) (hn : N.det ≠ 0) (a : Bit) :
    ∃ (i : I) (b : Bit), value (X i) M N a b ≠ 0 := by
  have ha : M a ≠ 0 := by
    intro he
    have hh := congrArg (fun T : Mat K => T a a)
      (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm))
    simp [Matrix.mul_apply,he] at hh
  obtain ⟨i,b,he⟩ := h (M a) ha
  let t (j : Bit) := ∑ k, M a k * X i k j
  have hh : N *ᵥ t ≠ 0 := by
    intro hz
    have hu := congrArg (fun u => N⁻¹ *ᵥ u) hz
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mulVec,mulVec_zero] at hu
    exact he (by simpa [t,Fin.sum_univ_two] using congrFun hu b)
  by_contra! hz
  exact hh (funext fun j => hz i j)

theorem column_live (h : Rows (transpose X)) (M N : Mat K) (hm : M.det ≠ 0) (hn : N.det ≠ 0) (b : Bit) :
    ∃ (i : I) (a : Bit), value (X i) M N a b ≠ 0 := by
  obtain ⟨i,a,ha⟩ := row_live h N M hn hm b
  refine ⟨i,a,Eq.trans_ne ?_ ha⟩
  simp only [value,transpose,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem live_stable (ho : r.w 0 ≤ r.w 1) (hx : Rows X) (hy : Rows (transpose X))
    (hh : r.w 0 < r.w 1 → ∃ j, X j 1 1 ≠ 0) : Stable X r r := by
  intro M N hm hn u v b hb
  apply weight_test ho
  · have hs (a) : ∃ c, b ≤ u a + v c := by
      obtain ⟨i,c,hc⟩ := row_live hx M N hm.1 hn.1 a
      exact ⟨c,hb i _ _ hc⟩
    have ht (c) : ∃ a, b ≤ u a + v c := by
      obtain ⟨i,a,ha⟩ := column_live hy M N hm.1 hn.1 c
      exact ⟨a,hb i _ _ ha⟩
    obtain ⟨a,h0⟩ := hs 0
    obtain ⟨e,h1⟩ := hs 1
    obtain ⟨f,h2⟩ := ht 0
    obtain ⟨g,h3⟩ := ht 1
    have he (i : Bit) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases he a with rfl|rfl <;> rcases he e with rfl|rfl <;>
      rcases he f with rfl|rfl <;> rcases he g with rfl|rfl <;>
      linarith only [h0,h1,h2,h3]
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

#print axioms live_stable
end
end SmithMixed.Flag.Joint.Wide
