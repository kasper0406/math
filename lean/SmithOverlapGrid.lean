import SmithOverlapLayer

/-! Block triangular families. At each score threshold the mass
of the diagonal pivots is bounded by the mass of all pivots, even
when the two pivot orders differ. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K A B C I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    {f : C → ℕ} {g : B → ℕ} {V : I × C × A → B × C → K} {q : Law B} {r : Law C}

def block (V : I × C × A → B × C → K) (c : C) (t : I × A) (b : B) :=
  V (t.1,c,t.2) (b,c)

def strip (V : I × C × A → B × C → K) (c : C) (t : I × A) (k : C × B) :=
  V (t.1,c,t.2) k.swap

theorem grid_mass (hi : Function.Injective f) (hj : Function.Injective g)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (hm : ∀ t k, V t k ≠ 0 → f t.2.1 ≤ f k.2)
    (m : B × C → ℕ) (hmi : Function.Injective m)
    (hmo : ∀ i j, q.w i.1 < q.w j.1 → m i < m j) :
    mass (r.prod q) (fun i => Pivot g (block V i.1) i.2) ≤ mass (q.prod r) (Pivot m V) := by
  classical
  let S := fun i : C × B => Pivot g (block V i.1) i.2
  have choose (i : C × B) : ∃ w, S i → combine (block V i.1) w i.2 ≠ 0 ∧
      ∀ j, combine (block V i.1) w j ≠ 0 → g j ≤ g i.2 := by
    by_cases h : S i
    · obtain ⟨w,hw⟩ := h
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using choose
  let F := fun i : C × B => combine (strip V i.1) (w i)
  have hc (i k) (h : F i k ≠ 0) : f i.1 ≤ f k.1 := by
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hm (t.1,i.1,t.2) k.swap (mul_ne_zero_iff.mp ht).2
  have hF : Tri S F := by
    obtain ⟨n,hni,hno⟩ := refine_order (fun i : C × B => toLex (f i.1,-(g i.2 : ℤ)))
    refine ⟨n,hni,fun i hS => ⟨(hw i hS).1,fun k hF => ?_⟩⟩
    rcases (hc i k hF).eq_or_lt with he | hlt
    · have hC := hi he
      have hh : g k.2 ≤ g i.2 := (hw i hS).2 k.2 (by
        have hK : k = (i.1,k.2) := Prod.ext hC.symm rfl
        exact (congrArg (F i) hK).symm.trans_ne hF)
      rcases hh.eq_or_lt with hg | hg
      · rw [show i = k from Prod.ext hC (hj hg.symm)]
      exact (hno i k (Prod.Lex.toLex_lt_toLex.mpr
        (.inr ⟨he,neg_lt_neg (by exact_mod_cast hg)⟩))).le
    exact (hno i k (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt))).le
  obtain ⟨G,hG,hg,hz⟩ := kernel_rows m hmi V
  have hh : mass (r.prod q) S + mass (q.prod r) (fun i => ¬ Pivot m V i) ≤ 1 := by
    refine grid_bound r q hF hG
      (fun i _ k h => le_of_not_gt fun hlt => (ho _ _ hlt).not_ge (hc i k h))
      (fun i _ k h => le_of_not_gt fun hlt => (hmo k i hlt).not_ge (hg _ _ h)) ?_
    intro i j _ hj
    rw [← Equiv.sum_comp (Equiv.prodComm B C)]
    simp only [F,combine,sum_mul,Equiv.prodComm_apply,Prod.swap_swap]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have ht := hz j hj (x.1,(i.1,x.2))
    refine Eq.trans ?_ (show w i x * (∑ k, G j k * V (x.1,(i.1,x.2)) k) = 0
      by rw [ht,mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp only [strip,Prod.swap_swap]; ring
  rw [mass_not] at hh
  exact le_of_sub_nonneg (by change 0 ≤ _ - mass (r.prod q) S; linarith)

theorem grid_cost (hi : Function.Injective f) (hj : Function.Injective g)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (hm : ∀ t k, V t k ≠ 0 → f t.2.1 ≤ f k.2)
    (m : B × C → ℕ) (hmi : Function.Injective m)
    (hmo : ∀ i j, q.w i.1 < q.w j.1 → m i < m j)
    (hq : ∀ i, 0 < q.w i) (hr : ∀ i, 0 < r.w i)
    (u : I × C × A → ℝ) (z : C × B → ℝ)
    (hp : ∀ i : C × B, Pivot g (block V i.1) i.2)
    (hz : ∀ a (i : C × B), z i < a ↔ Pivot g (block (mask V (fun t => u t < a)) i.1) i.2) :
    ∃ y : B × C → ℝ, (q.prod r).mean y ≤ (r.prod q).mean z ∧
      ∀ i, Pivot m (mask V (fun t => u t ≤ y i)) i := by
  have hv : ∀ i, Pivot m V i := by
    refine mass_full (p := q.prod r) (fun k => mul_pos (hq _) (hr _)) ?_
    refine le_trans ?_ (grid_mass hi hj ho hm m hmi hmo)
    unfold mass ind
    simp only [hp,ite_true,Law.mean_const,le_refl]
  obtain ⟨y,hy,hy'⟩ := earliest V m u hv
  refine ⟨y,distribution _ _ (fun t => ?_),hy⟩
  have hm' (i k) (h : mask V (fun t' => u t' < t) i k ≠ 0) : f i.2.1 ≤ f k.2 := by
    unfold mask at h
    split at h
    · exact hm i k h
    contradiction
  have he := grid_mass hi hj ho hm' m hmi hmo
  have hl : (fun i : C × B => Pivot g (block (mask V (fun t' => u t' < t)) i.1) i.2) =
      fun i => ¬t ≤ z i := funext fun i => propext ((hz t i).symm.trans not_le.symm)
  have hr' : Pivot m (mask V (fun t' => u t' < t)) = fun i => ¬t ≤ y i :=
    funext fun i => propext ((hy' t i).symm.trans not_le.symm)
  rw [hl,hr',mass_not,mass_not] at he
  linarith

#print axioms grid_cost
end
end SmithMixed.Flag.Bridge.Overlap
