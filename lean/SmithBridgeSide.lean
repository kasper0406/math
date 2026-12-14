import SmithBridgePivot
import SmithOblique

/-! A selected family of rows in C×A yields partial contractions on C×B.
Within each C layer, balance of X charges at least the mass of the
selected rows to its last pivots in B. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A B C I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I]

def value (X : A → B → K) (M : Matrix A A K) (N : Matrix B B K) (i : A) (j : B) :=
  ∑ b, N j b * ∑ a, M i a * X a b

def Stable (X : I → A → B → K) (p : Law A) (q : Law B) :=
  ∀ M N, Adapted p M → Adapted q N → ∀ u v b,
    (∀ i a j, value (X i) M N a j ≠ 0 → b ≤ u a + v j) → b ≤ p.mean u + q.mean v

def part (X : A → B → K) (M : Matrix (C × A) (C × A) K)
    (i : C × A) (k : C × B) := ∑ a, M i (k.1,a) * X a k.2

open scoped Classical in
def pieces (X : I → A → B → K) (M : Matrix (C × A) (C × A) K)
    (P : C × A → Prop) (c : C) (t : I × A) (k : C × B) :=
  if P (c,t.2) then part (X t.1) M (c,t.2) k else 0

def layer (X : I → A → B → K) (M : Matrix (C × A) (C × A) K)
    (P : C × A → Prop) (c : C) (t : I × A) (b : B) := pieces X M P c t (c,b)

def key (f : C → ℕ) (p : Law A) (i : C × A) := toLex (f i.1,p.w i.2)

variable {p : Law A} {q : Law B} {r : Law C} {X : I → A → B → K}
    {f : C → ℕ} {M : Matrix (C × A) (C × A) K}

omit [Fintype C] [DecidableEq C] [DecidableEq A] in
theorem outer {i j : C × A} (h : key f p i ≤ key f p j) : f i.1 ≤ f j.1 :=
  le_of_not_gt fun he => h.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl he))

theorem diagonal_adapted (hi : Function.Injective f) (hd : M.det ≠ 0)
    (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j) (c : C) :
    Adapted p (slice M c) := by
  have hn : Function.Injective (fun i => (f i : ℝ)) :=
    fun i j he => hi (Nat.cast_injective (R := ℝ) he)
  refine ⟨ordered_slice hn hd (fun i j h => Nat.cast_le.mpr (outer (hm _ _ h))) _,?_⟩
  intro i j h
  exact le_of_not_gt fun hlt =>
    (hm (c,i) (c,j) h).not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hlt⟩))

omit [Fintype C] [DecidableEq C] in
theorem layer_mass (h : Stable X p q) (P : C × A → Prop) (c : C)
    (ha : Adapted p (slice M c)) (g : B → ℕ) (hi : Function.Injective g)
    (ho : ∀ i j, q.w i < q.w j → g i < g j) :
    mass p (fun a => P (c,a)) ≤ mass q (Pivot g (layer X M P c)) := by
  classical
  obtain ⟨N,hn,he⟩ := eliminate q g hi ho (layer X M P c)
  let u := ind (fun a => P (c,a))
  let v := ind (Pivot g (layer X M P c))
  have hz : 0 ≤ p.mean (fun a => -u a) + q.mean v := by
    refine h _ _ ha hn _ _ _ (fun i a j hh => ?_)
    by_cases hP : P (c,a)
    · have hJ : Pivot g (layer X M P c) j := by
        apply he j (i,a)
        simpa only [layer,pieces,hP,ite_true,part,value,slice,Matrix.of_apply] using hh
      simp [u,v,ind,hP,hJ]
    simp only [u,v,ind,hP,ite_false,neg_zero,zero_add]
    split <;> simp
  have hc : p.mean (fun a => -u a) = -p.mean u := by simp [Law.mean]
  rw [hc] at hz
  rw [add_comm,← sub_eq_add_neg] at hz
  exact sub_nonneg.mp hz

omit [Fintype C] [DecidableEq C] [DecidableEq B] [Fintype B] [DecidableEq A] in
theorem part_order (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (P : C × A → Prop) {c : C} {w : I × A → K} {k : C × B}
    (h : combine (pieces X M P c) w k ≠ 0) : f c ≤ f k.1 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero h
  have he := (mul_ne_zero_iff.mp ht).2
  unfold pieces at he
  split at he
  · obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero he
    exact outer (hm _ _ (mul_ne_zero_iff.mp ha).1)
  contradiction

theorem expand (h : Stable X p q) (hi : Function.Injective f)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (P : C × A → Prop) :
    ∃ (S : C × B → Prop) (F : C × B → C × B → K),
      mass (r.prod p) P ≤ mass (r.prod q) S ∧ Tri S F ∧
      (∀ i, S i → ∀ k, F i k ≠ 0 → r.w i.1 ≤ r.w k.1) ∧
      ∀ i, S i → ∃ w, F i = combine (pieces X M P i.1) w := by
  classical
  obtain ⟨g,hi',ho'⟩ := refine_order q.w
  let S := fun i : C × B => Pivot g (layer X M P i.1) i.2
  have choose (i : C × B) : ∃ w, S i → combine (layer X M P i.1) w i.2 ≠ 0 ∧
      ∀ j, combine (layer X M P i.1) w j ≠ 0 → g j ≤ g i.2 := by
    by_cases h : S i
    · obtain ⟨w,hw⟩ := h
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using choose
  let F := fun i : C × B => combine (pieces X M P i.1) (w i)
  refine ⟨S,F,?_,?_,?_,fun i _ => ⟨w i,rfl⟩⟩
  · unfold mass
    rw [Law.prod_mean,Law.prod_mean]
    exact r.mean_mono fun c _ => layer_mass h P c (diagonal_adapted hi hd hm c) g hi' ho'
  · obtain ⟨m,hmi,hmo⟩ := refine_order (fun i : C × B => toLex (f i.1,-(g i.2 : ℤ)))
    refine ⟨m,hmi,fun i hS => ⟨(hw i hS).1,fun k hF => ?_⟩⟩
    rcases (part_order hm P hF).eq_or_lt with he | hlt
    · have hc := hi he
      have hh : g k.2 ≤ g i.2 := (hw i hS).2 k.2 (by
        have hK : k = (i.1,k.2) := Prod.ext hc.symm rfl
        exact (congrArg (F i) hK).symm.trans_ne hF)
      rcases hh.eq_or_lt with hg | hg
      · rw [show i = k from Prod.ext hc (hi' hg.symm)]
      exact (hmo i k (Prod.Lex.toLex_lt_toLex.mpr
        (.inr ⟨he,neg_lt_neg (by exact_mod_cast hg)⟩))).le
    exact (hmo i k (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt))).le
  exact fun _ _ _ h => le_of_not_gt fun hlt => (ho _ _ hlt).not_ge (part_order hm P h)

#print axioms expand
end
end SmithMixed.Flag.Bridge
