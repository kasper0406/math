import SmithLiftSample

/-! The involution from SmithWitnessAlternant needs only the length
inequalities. No ordering of the chosen tensor slots is needed here. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

section Words
variable {D : Type} [DecidableEq D] {n : ℕ} {x : Word n D} {f w : D → ℕ}

theorem untouched_loose (hd : Content w x) (hl : ∀ i j, f i < f j → w j ≤ w i) {i j : D} (hij : f i < f j)
    {S : Finset (Fin n)} (hs : S.card < w j) :
    ∃ a b, x a = i ∧ x b = j ∧ col x a = col x b ∧ col x a ∉ S.image (col x) := by
  have hn : ¬ range (w j) ⊆ S.image (col x) := by
    intro he
    exact hs.not_ge ((card_range _).symm.le.trans ((card_le_card he).trans card_image_le))
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hn
  obtain ⟨a,ha,ha'⟩ := at_col (x := x) (i := i) (k := k)
    (by rw [hd]; exact (mem_range.mp hk).trans_le (hl _ _ hij))
  obtain ⟨b,hb,hb'⟩ := at_col (x := x) (i := j) (k := k)
    (by rw [hd]; exact mem_range.mp hk)
  exact ⟨a,b,ha,hb,ha'.trans hb'.symm,ha' ▸ hk'⟩

variable [Fintype D]

theorem loose_relations (hd : Content w x) (hl : ∀ i j, f i < f j → w j ≤ w i) (K : Type) [Field K] :
    Relations f w (alternant K (group (col x)) x) := by
  classical
  constructor
  · intro y hy
    obtain ⟨a,_,rfl⟩ := supported hy
    exact shifted_content hd _
  intro i j hij z S hs
  obtain ⟨a,b,ha,hb,hc,hn⟩ := untouched_loose hd hl hij hs
  have hne : a ≠ b := fun he => hij.ne (congrArg f (ha.symm.trans ((congrArg x he).trans hb)))
  let τ := Equiv.swap a b
  have ht : τ ∈ group (col x) := swap_mem hc
  have hh : τ ≠ 1 := by
    intro he
    have := congrArg (fun g : Slots n => g a) he
    exact hne (by simpa [τ,eq_comm] using this)
  rw [test_alt]
  refine sum_involution (fun g _ => τ*g) ?_
    (fun g _ _ he => hh (mul_right_cancel (show τ*g = 1*g by simpa using he)))
    (fun _ _ => mem_univ _) (fun g _ => by simp [τ])
  intro g _
  by_cases hg : g ∈ group (col x)
  · have he := mix_involution ha hb hc hn z hg
    have hv : signed K (group (col x)) τ = -1 := by
      simp only [signed,ite_eq_left ht,τ,Equiv.Perm.sign_swap hne]
      simp
    rw [signed_mul τ hg,hv]
    simp only [show Mix i j z S (shift (τ*g) x) ↔ _ from he]
    split <;> simp
  have hg' : τ*g ∉ group (col x) := fun h' =>
    hg (by simpa using (group (col x)).mul_mem ((group _).inv_mem ht) h')
  simp [signed,hg,hg']

end Words
section Grids

variable {K L : Type} [Field K] [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {n : L → ℕ} {f w : ∀ l, A l → ℕ}

theorem loose_product (x : Grid n A) (hd : ∀ l, Content (w l) (x l))
    (hl : ∀ l i j, f l i < f l j → w l j ≤ w l i) :
    JointRelations f w (standardProduct K x) := by
  classical
  intro l y
  have hh := loose_relations (hd l) (hl l) K
  constructor
  · intro u hu
    rw [prod_apply] at hu
    exact hh.content _ (mul_ne_zero_iff.mp hu).2
  intro i j hij z S hs
  have he := hh.vanish i j hij z S hs
  let c := ∏ k ∈ univ.erase l, alternant K (group (col (x k))) (x k) (y k)
  simp only [test,prod_apply]
  have hz := congrArg (c * ·) he
  simp only [test,mul_sum,mul_ite,mul_zero,c] at hz
  exact hz

#print axioms loose_product
end Grids
end
end SmithMixed.Flag.Joint.Highest
