import SmithWitnessShape

/-! The signed column sum of a standard word satisfies the linear
relations. A free column supplies a fixed-point-free involution for
each equation, including in positive characteristic. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] {n : ℕ} {x y : Word n D}
    {f w : D → ℕ} {G : Subgroup (Slots n)}

theorem signed_inv (K : Type) [Field K] (G : Subgroup (Slots n)) (a : Slots n) :
    signed K G a⁻¹ = signed K G a := by
  classical
  simp [signed]

theorem forward (K : Type) [Field K] (G : Subgroup (Slots n)) (x y : Word n D) :
    alternant K G x y = ∑ a : Slots n, signed K G a * (if shift a x = y then 1 else 0) := by
  unfold alternant
  rw [← Equiv.sum_comp (Equiv.inv (Slots n))]
  refine sum_congr rfl fun a _ => ?_
  have he : shift a⁻¹ y = x ↔ shift a x = y := by
    change (shift a).symm y = x ↔ _
    rw [Equiv.symm_apply_eq,eq_comm]
  simp only [Equiv.inv_apply,signed_inv,he]

theorem supported (h : alternant K G x y ≠ 0) : ∃ a ∈ G, shift a x = y := by
  rw [forward] at h
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hg : a ∈ G
  · exact ⟨a,hg,by by_contra he; exact ha (by simp [he])⟩
  exact (ha (by simp [signed,hg])).elim

theorem unit (K : Type) [Field K] (x : Word n D) :
    alternant K (group (col x)) x x = 1 := by
  unfold alternant
  rw [sum_eq_single 1]
  · have he : shift (1 : Slots n) x = x := rfl
    simp [he,signed]
  · intro a _ hne
    by_cases hg : a ∈ group (col x)
    · have h' : shift a x ≠ x := fun h => hne (group_free hg (Subgroup.one_mem _) h)
      simp [h']
    simp [signed,hg]
  · simp

theorem shifted_content (h : Content w x) (a : Slots n) : Content w (shift a x) := by
  intro i
  rw [← h i]
  exact card_equiv a (by intro k; simp only [places,mem_filter,mem_univ,true_and]; rfl)

theorem untouched (h : Standard f w x) {i j : D} (hij : f i < f j)
    {S : Finset (Fin n)} (hs : S.card < w j) :
    ∃ a b, x a = i ∧ x b = j ∧ col x a = col x b ∧ col x a ∉ S.image (col x) := by
  have hn : ¬ range (w j) ⊆ S.image (col x) := by
    intro he
    exact hs.not_ge ((card_range _).symm.le.trans ((card_le_card he).trans card_image_le))
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hn
  obtain ⟨a,ha,ha'⟩ := at_col (x := x) (i := i) (k := k)
    (by rw [h.content]; exact (mem_range.mp hk).trans_le (h.length _ _ hij))
  obtain ⟨b,hb,hb'⟩ := at_col (x := x) (i := j) (k := k)
    (by rw [h.content]; exact mem_range.mp hk)
  exact ⟨a,b,ha,hb,ha'.trans hb'.symm,ha' ▸ hk'⟩

theorem mix_involution {S : Finset (Fin n)} {a b : Fin n} {i j : D}
    (hi : x a = i) (hj : x b = j) (hc : col x a = col x b)
    (hs : col x a ∉ S.image (col x)) (z : Word n D)
    {g : Slots n} (hg : g ∈ group (col x)) :
    Mix i j z S (shift (Equiv.swap a b * g) x) ↔ Mix i j z S (shift g x) := by
  unfold Mix
  refine forall_congr' fun p => ?_
  have het (h : col x (g p) = col x a) : p ∉ S :=
    fun h' => hs (mem_image.mpr ⟨p,h',(hg p).symm.trans h⟩)
  by_cases he : g p = a
  · have hn := het (congrArg (col x) he)
    simp only [shift,Equiv.coe_fn_mk,Equiv.Perm.mul_apply,he,Equiv.swap_apply_left,hi,hj]
    grind
  by_cases he' : g p = b
  · have hn := het ((congrArg (col x) he').trans hc.symm)
    simp only [shift,Equiv.coe_fn_mk,Equiv.Perm.mul_apply,he',Equiv.swap_apply_right,hi,hj]
    grind
  simp [shift,Equiv.swap_apply_def,he,he']

variable [Fintype D]

theorem test_alt (K : Type) [Field K] (G : Subgroup (Slots n))
    (x z : Word n D) (i j : D) (S : Finset (Fin n))
    [DecidablePred (Mix i j z S)] :
    test i j z S (alternant K G x) =
      ∑ a : Slots n, if Mix i j z S (shift a x) then signed K G a else 0 := by
  classical
  unfold test
  simp only [forward,Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (shift a x)]
  · split <;> simp_all
  · intro y _ hne
    simp [Ne.symm hne]
  · simp

theorem Standard.relations (h : Standard f w x) (K : Type) [Field K] :
    Relations f w (alternant K (group (col x)) x) := by
  classical
  constructor
  · intro y hy
    obtain ⟨a,_,rfl⟩ := supported hy
    exact shifted_content h.content _
  intro i j hij z S hs
  obtain ⟨a,b,ha,hb,hc,hn⟩ := untouched h hij hs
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

#print axioms Standard.relations
end
end SmithMixed.Flag.Joint.Highest
