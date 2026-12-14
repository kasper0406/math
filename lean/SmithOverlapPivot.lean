import SmithBridgeOneSide

/-! Earliest appearance of the final pivot for a family of scored vectors.
The scores may depend on both a row and its passive label. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K B T : Type} [Field K] [Fintype B] [DecidableEq B] [Fintype T]

open scoped Classical in
def mask (V : T → B → K) (P : T → Prop) (t : T) (b : B) :=
  if P t then V t b else 0

omit [Fintype B] [DecidableEq B] in
theorem up {g : B → ℕ} {V : T → B → K} {P Q : T → Prop} {b : B}
    (h : Pivot g (mask V P) b) (hp : ∀ t, P t → Q t) : Pivot g (mask V Q) b := by
  classical
  obtain ⟨w,hw,hh⟩ := h
  let z := fun t => if P t then w t else 0
  have he (j) : combine (mask V Q) z j = combine (mask V P) w j := by
    refine sum_congr rfl fun t _ => ?_
    by_cases h : P t
    · simp [mask,z,h,hp t h]
    simp [mask,z,h]
  exact ⟨z, (he b).trans_ne hw,fun j hj => hh j ((he j).symm.trans_ne hj)⟩

omit [Fintype B] [DecidableEq B] in
theorem earliest (V : T → B → K) (g : B → ℕ) (u : T → ℝ)
    (h : ∀ b, Pivot g V b) :
    ∃ z : B → ℝ, (∀ b, Pivot g (mask V (fun t => u t ≤ z b)) b) ∧
      ∀ a b, z b < a ↔ Pivot g (mask V (fun t => u t < a)) b := by
  classical
  suffices hh : ∀ b, ∃ d : ℝ, Pivot g (mask V (fun t => u t ≤ d)) b ∧
      ¬ Pivot g (mask V (fun t => u t < d)) b by
    choose z hz hn using hh
    refine ⟨z,hz,fun a b => ⟨fun ha => up (hz b) fun t ht => ht.trans_lt ha,fun hp => ?_⟩⟩
    exact lt_of_not_ge fun ha => hn b (up hp fun t ht => ht.trans_le ha)
  intro b
  let R := univ.image u
  have hne : R.Nonempty := by
    obtain ⟨w,hw,_⟩ := h b
    obtain ⟨t,_,_⟩ := exists_ne_zero_of_sum_ne_zero hw
    exact ⟨u t,mem_image_of_mem u (mem_univ _)⟩
  let Z := R.filter (fun d => Pivot g (mask V (fun t => u t ≤ d)) b)
  have he : Z.Nonempty := by
    refine ⟨R.max' hne,mem_filter.mpr ⟨R.max'_mem hne,?_⟩⟩
    have hu (t) : u t ≤ R.max' hne := le_max' R _ (mem_image_of_mem _ (mem_univ _))
    have hh : mask V (fun t => u t ≤ R.max' hne) = V := by ext; simp [mask,hu]
    rw [hh]; exact h b
  let d := Z.min' he
  refine ⟨d,(mem_filter.mp (Z.min'_mem _)).2,fun hp => ?_⟩
  have hr : (R.filter (fun a => a < d)).Nonempty := by
    obtain ⟨w,hw,_⟩ := hp
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hw
    have hne := (mul_ne_zero_iff.mp ht).2
    exact ⟨u t,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
      by_contra fun hh => hne (by simp [mask,hh])⟩⟩
  have hr' := mem_filter.mp ((R.filter (fun a => a < d)).max'_mem hr)
  exact hr'.2.not_ge (min'_le Z _ (mem_filter.mpr ⟨hr'.1,
    up hp (fun t ht => le_max' (R.filter (fun a => a < d)) (u t) (mem_filter.mpr ⟨mem_image_of_mem u (mem_univ t),ht⟩))⟩))

variable {A I : Type} [Fintype I] [Fintype A] [DecidableEq A] {X : I → A → B → K}
    {p : Law A} {q : Law B} {d : I → ℝ} {e : ℝ} {M : Matrix A A K}

theorem visible (h : Offset X p q d e) (hq : ∀ b, 0 < q.w b)
    (hm : Adapted p M) {N : Matrix B B K} (hn : Adapted q N) (b : B) :
    ∃ i a, value (X i) M N a b ≠ 0 := by
  classical
  obtain ⟨c,hc⟩ := (Set.finite_range d).bddAbove
  by_contra! hh
  let v := fun j => if b = j then (e-c-1) / q.w b else 0
  have hk : e ≤ p.mean (fun _ => c) + q.mean v := by
    refine h _ _ hm hn _ _ (fun i a j ha => ?_)
    have hj : b ≠ j := by rintro rfl; exact ha (hh i a)
    simpa [v,hj] using hc (Set.mem_range_self i)
  have hv : q.mean v = e-c-1 := by
    simp [Law.mean,v,mul_ite,mul_div_cancel₀ _ (hq b).ne']
  rw [Law.mean_const,hv] at hk
  linarith

#print axioms earliest
#print axioms visible
end
end SmithMixed.Flag.Bridge.Overlap
