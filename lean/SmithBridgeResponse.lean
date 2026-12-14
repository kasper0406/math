import SmithBridgeCosts

/-! Transform arbitrary two-legged probes simultaneously through one
balanced matrix family. Each probe may have its own score offset. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A B C D I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {p : Law A} {q : Law B} {r : Law C} {s : Law D} {X : I → A → B → K}
    {f : C → ℕ} {g : B → ℕ} {M : Matrix (C × A) (C × A) K}
    {N : Matrix (B × D) (B × D) K}

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem pair_probes {P : C × A → Prop} (Y : D → C → K) (b : B) (d : D)
    (w : I × (C × A) → K)
    (he : ∑ k : B × C, combine (restricted X M P) w k * part Y N (b,d) k ≠ 0) :
    ∃ i a, P a ∧ cross (X i) Y M N a (b,d) ≠ 0 := by
  classical
  simp only [combine,sum_mul] at he
  rw [sum_comm] at he
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero he
  by_cases hp : P j.2
  · refine ⟨j.1,j.2,hp,fun hz => hj ?_⟩
    rw [cross,← Equiv.sum_comp (Equiv.prodComm B C)] at hz
    simp only [restricted,hp,ite_true,mul_assoc,← mul_sum]
    simpa only [Equiv.prodComm_apply,Prod.swap_swap,hz,mul_zero] using
      congrArg (w j * ·) hz
  simp [restricted,hp] at hj

omit [DecidableEq D] in
theorem transfer (hq : ∀ i, 0 < q.w i) (hr : ∀ i, 0 < r.w i)
    (h : Stable X p q) (hi : Function.Injective f) (hj : Function.Injective g)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (ho' : ∀ i j, q.w i < q.w j → g i < g j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (hn : ∀ i j, N i j ≠ 0 → key g s i ≤ key g s j)
    (u : C × A → ℝ) :
    ∃ (z : B × C → ℝ) (H : B → Matrix C C K), (q.prod r).mean z ≤ (r.prod p).mean u ∧
      (∀ b, Adapted r (H b)) ∧ ∀ (Y : D → C → K) b d c,
      value Y (slice N b) (H b) d c ≠ 0 →
        ∃ i a, u a ≤ z (b,c) ∧ cross (X i) Y M N a (b,d) ≠ 0 := by
  classical
  obtain ⟨m,hmi,hmo⟩ := refine_order (fun k : B × C => toLex (g k.1,-(f k.2 : ℤ)))
  have hmo' (i j : B × C) (h : q.w i.1 < q.w j.1) : m i < m j :=
    hmo _ _ (Prod.Lex.toLex_lt_toLex.mpr (.inl (ho' _ _ h)))
  obtain ⟨z,hz,hp⟩ := pivot_cost hq hr h hi ho hd hm m hmi hmo' u
  unfold Pivot at hp
  choose w hw hw' using hp
  let R := fun k => combine (restricted X M (fun j => u j ≤ z k)) (w k)
  let H := fun b => Matrix.of fun c t => R (b,c) (b,t)
  have hc (b c t) (h : H b c t ≠ 0) : f c ≤ f t := by
    by_contra! hlt
    exact (hmo (b,c) (b,t) (Prod.Lex.toLex_lt_toLex.mpr
      (.inr ⟨rfl,neg_lt_neg (by exact_mod_cast hlt)⟩))).not_ge (hw' (b,c) (b,t) h)
  refine ⟨z,H,hz,fun b => ⟨?_,fun c t h => le_of_not_gt fun hlt =>
    (ho _ _ hlt).not_ge (hc b c t h)⟩,?_⟩
  · rw [tri_det hi (hc b)]
    exact prod_ne_zero_iff.mpr fun c _ => hw (b,c)
  intro Y b d c he
  refine pair_probes (P := fun a => u a ≤ z (b,c)) Y _ _ (w (b,c)) ?_
  rw [Fintype.sum_prod_type,sum_eq_single b]
  · exact he
  · intro j _ hjb
    apply sum_eq_zero
    intro k _
    by_contra hen
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hen
    have hl : g j ≤ g b := le_of_not_gt fun hlt =>
      (hmo (b,c) (j,k) (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt))).not_ge (hw' _ _ hx)
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hy
    exact hjb (hj (le_antisymm hl (outer (hn _ _ (mul_ne_zero_iff.mp ht).1))))
  · simp

#print axioms transfer
end
end SmithMixed.Flag.Bridge
