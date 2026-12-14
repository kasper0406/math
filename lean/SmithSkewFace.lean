import SmithSkewProduct

/-! If the total light mass on a set of legs is below one, every
adapted change has a word heavy on that entire set. -/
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

variable {I : Type} {c : I → (L → Bit) → K}

theorem face (h : Balanced (grid (fun _ : L => Bit)) c p)
    (G : L → Mat K) (hg : ∀ l,Adapted (p l) (G l)) (S : Finset L)
    (hs : ∑ l ∈ S, (p l).w 0 < 1) :
    ∃ (j : I) (e : L → Bit), act (grid _) (c j) G e ≠ 0 ∧ ∀ l ∈ S, e l = 1 := by
  let f (l : L) (i : Bit) : ℝ := if l ∈ S then mark 0 i else 0
  have ha (l i) : 0 ≤ f l i := by unfold f mark; split_ifs <;> norm_num
  by_contra! hz
  have hh := (h G hg).test f 1 (by
    intro e he
    obtain ⟨j,hj⟩ := active.mp he
    obtain ⟨l,hl,hne⟩ := hz j e hj
    have hu := single_le_sum (f:=fun i => f i (e i)) (fun i _ => ha i _) (mem_univ l)
    have h0 : e l = 0 := by unfold Bit at *; omega
    simpa [f,mark,h0,hl] using hu)
  have he (l) : (p l).mean (f l) = if l ∈ S then (p l).w 0 else 0 := by
    by_cases h : l ∈ S <;> simp [Law.mean,f,mark,h]
  simp only [he,sum_ite_mem,univ_inter] at hh
  exact hs.not_ge hh

theorem wipe (u v : K) {r : Law Bit} (hr : r.w 0 = r.w 1) :
    ∃ G : Mat K, Adapted r G ∧ G 1 0 * u + G 1 1 * v = 0 := by
  have ht (i j) : r.w i ≤ r.w j := by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hr.le | exact hr.ge
  by_cases hu : u=0
  · exact ⟨!![0,1;1,0],⟨by simp [det_fin_two],fun i j _ => ht i j⟩,by simp [hu]⟩
  exact ⟨!![1,0;-v,u],⟨by simp [det_fin_two,hu],fun i j _ => ht i j⟩,by simp; ring⟩

theorem expansion (G : L → Mat K) (e : L → Bit) :
    act (grid (fun _ : L => Bit)) (pair x y ()) G e =
      (∏ l,(G l *ᵥ x l) (e l)) + ∏ l,(G l *ᵥ y l) (e l) := by
  simp only [act,grid,pair,word,mulVec,dotProduct,Fintype.prod_sum,prod_mul_distrib,
    add_mul,sum_add_distrib]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_comm _ _

#print axioms face
#print axioms expansion
end
end SmithMixed.Flag.Joint.Skew
