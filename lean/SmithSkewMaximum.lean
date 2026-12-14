import SmithSkewTied

/-! A light-supported factor forces maximal light mass under balance. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}

variable (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 < (p l).w 1)
    (o : L) (hx : x o 1 = 0)

include h hp hl hx in
theorem opposite (l : L) : y l 1 ≠ 0 := by
  intro hy
  by_cases hn : o=l
  · subst l
    exact independent h o (hp o) (by simp [hx,hy])
  have he (k) : (p k).w 0 + (p k).w 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (p k).total
  have ht : ∑ k ∈ ({o,l}:Finset L), (p k).w 0 < 1 := by
    rw [sum_insert (by simpa using hn),sum_singleton]
    linarith only [he o,he l,hl o,hl l]
  obtain ⟨u,e,he',hf⟩ := face h (fun _ => 1)
    (fun k => (block_identity (p k)).adapted) _ ht
  cases u
  apply he'
  rw [expansion,prod_eq_zero (mem_univ o) (by simp [hf o (by simp),hx]),
    prod_eq_zero (mem_univ l) (by simp [hf l (by simp),hy]),zero_add]

include h hp hl hx in
theorem maximal (l : L) : (p l).w 0 ≤ (p o).w 0 := by
  by_cases hn : o=l
  · subst l; exact le_rfl
  have hy := opposite h hp hl o hx l
  let H : Mat K := !![y l 1,-y l 0;0,1]
  have hh : Adapted (p l) H := by
    refine ⟨by simp [H,det_fin_two,hy],?_⟩
    intro i j he
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact (hl l).le | skip
    simp [H] at he
  let W (a : L) := if a=l then H else 1
  let f (k : L) (i : Bit) := (if k=o then mark 0 i else 0) + (if k=l then mark 1 i else 0)
  have he := (h W (change l H hh)).test f 1 (by
    intro e he
    obtain ⟨u,hu⟩ := active.mp he
    simp only [f,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    by_cases h0 : e o = 0
    · simp [mark,h0]; split <;> norm_num
    by_cases h1 : e l = 1
    · simp [mark,h1]; split <;> norm_num
    have h2 : e o = 1 := by unfold Bit at *; omega
    have h3 : e l = 0 := by unfold Bit at *; omega
    have ha : (W o *ᵥ x o) (e o) = 0 := by simp [W,hn,h2,hx]
    have hb : (W l *ᵥ y l) (e l) = 0 := by
      simp [W,H,h3,mulVec,dotProduct,Fin.sum_univ_two]; ring
    cases u
    exact (hu (by rw [expansion,prod_eq_zero (mem_univ o) ha,
      prod_eq_zero (mem_univ l) hb,add_zero])).elim)
  have hm (k) : (p k).mean (f k) = (if k=o then (p k).w 0 else 0) +
      (if k=l then (p k).w 1 else 0) := by
    by_cases h1 : k=o <;> by_cases h2 : k=l <;>
      simp [Law.mean,f,Fin.sum_univ_two,mark,h1,h2]
  simp only [hm,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at he
  have ht : (p l).w 0 + (p l).w 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (p l).total
  linarith only [he,ht]

#print axioms opposite
#print axioms maximal
end
end SmithMixed.Flag.Joint.Skew
