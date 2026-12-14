import SmithInsideWeights

/-! Assign the pivot enough probability to cover each product term. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

theorem allocate (ha : 0 < (p o).w 0) (hu : (p o).w 0 < (p o).w 1)
    (hm : ∀ l, (p l).w 0 ≤ (p o).w 0) (ht : Budget p o) :
    ∃ X Y : L → ℝ, (∀ l, 0 ≤ X l ∧ X l ≤ 1) ∧ (∀ l, 0 ≤ Y l ∧ Y l ≤ 1) ∧
      1 ≤ ∑ l, X l ∧ 1 ≤ ∑ l, Y l ∧ Y o = 1-X o ∧
      ∀ l, l ≠ o → X l = chanceX ((p o).w 0) ((p l).w 0) ∧
        Y l = chanceY ((p o).w 0) ((p l).w 0) := by
  let u := fun l => chanceX ((p o).w 0) ((p l).w 0)
  let v := fun l => chanceY ((p o).w 0) ((p l).w 0)
  let t := max (1 - ∑ l ∈ univ.erase o, u l) 0
  have h0 : (p o).w 0 < 1 - (p o).w 0 := by linarith only [Wide.bit_total (p o),hu]
  have hw (l : L) : 0 ≤ u l ∧ u l ≤ 1 ∧ 0 ≤ v l ∧ v l ≤ 1 := by
    obtain ⟨_,_,a,b,c',d',_⟩ := tilt ha h0 ((p l).nn 0) (hm l)
    exact ⟨a,b,c',d'⟩
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t ≤ 1 := max_le (sub_le_self _ (sum_nonneg fun l _ => (hw l).1)) zero_le_one
  have htx : 1 - ∑ l ∈ univ.erase o, u l ≤ t := le_max_left _ _
  have hty : t ≤ ∑ l ∈ univ.erase o, v l := by
    change 1 ≤ ∑ l ∈ univ.erase o, (u l + v l) at ht
    rw [sum_add_distrib] at ht
    exact max_le (by linarith only [ht]) (sum_nonneg fun l _ => (hw l).2.2.1)
  let X := fun l => if l=o then t else u l
  let Y := fun l => if l=o then 1-t else v l
  refine ⟨X,Y,?_,?_,?_,?_,by simp [X,Y],fun l hl => by simp [X,Y,hl,u,v]⟩
  · intro l
    by_cases h : l=o
    · simpa [X,h] using And.intro ht0 ht1
    simpa [X,h] using And.intro (hw l).1 (hw l).2.1
  · intro l
    by_cases h : l=o
    · simp [Y,h,ht0,ht1]
    simpa [Y,h] using (hw l).2.2
  · have hs : ∑ l ∈ univ.erase o, X l = ∑ l ∈ univ.erase o, u l :=
      sum_congr rfl fun l hl => ite_eq_right (mem_erase.mp hl).1
    rw [← add_sum_erase _ X (mem_univ o),hs,show X o = t by simp [X]]
    linarith only [htx]
  have hs : ∑ l ∈ univ.erase o, Y l = ∑ l ∈ univ.erase o, v l :=
    sum_congr rfl fun l hl => ite_eq_right (mem_erase.mp hl).1
  rw [← add_sum_erase _ Y (mem_univ o),hs,show Y o = 1-t by simp [Y]]
  linarith only [hty]

#print axioms allocate
end
end SmithMixed.Flag.Joint.Inside
