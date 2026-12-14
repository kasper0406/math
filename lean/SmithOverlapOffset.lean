import SmithOverlapTransfer

/-! Two families with independent label-dependent thresholds.
The product inherits the sum of the two lower bounds over all mixed bases. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K A B C D I J : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {p : Law A} {q : Law B} {r : Law C} {s : Law D} {X : I → A → B → K}
    {Y : J → D → C → K} {M : Matrix (C × A) (C × A) K}
    {N : Matrix (B × D) (B × D) K} {a : J → ℝ} {e : ℝ} {α : I → ℝ} {E : ℝ}

theorem ordered_offset (hq : ∀ i, 0 < q.w i) (hr : ∀ i, 0 < r.w i)
    (hx : Offset X p q α E) (hy : Offset Y s r a e)
    {f : C → ℕ} {g : B → ℕ} (hi : Function.Injective f) (hj : Function.Injective g)
    (ho : ∀ i j, r.w i < r.w j → f i < f j) (ho' : ∀ i j, q.w i < q.w j → g i < g j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (hd' : N.det ≠ 0) (hn : ∀ i j, N i j ≠ 0 → key g s i ≤ key g s j)
    (u : C × A → ℝ) (v : B × D → ℝ)
    (ha : ∀ x y i j, cross (X x) (Y y) M N i j ≠ 0 → α x + a y ≤ u i + v j) :
    E + e ≤ (r.prod p).mean u + (q.prod s).mean v := by
  obtain ⟨z,H,hz,hH,hh⟩ := transfer hq hr hx hi hj ho ho' hd hm hn u
  refine le_trans ?_ (add_le_add_left hz ((q.prod s).mean v))
  rw [add_assoc]
  apply add_le_add_right
  rw [Law.prod_mean,Law.prod_mean,← Law.mean_add,← q.mean_const e]
  refine q.mean_mono fun b _ => ?_
  rw [add_comm]
  refine hy _ _ (diagonal_adapted hj hd' hn b) (hH b) _ _ ?_
  intro y d c he
  obtain ⟨i,j,hj',he'⟩ := hh _ b d c he
  have hk : α i + a y ≤ u j + v (b,d) := ha i y j (b,d) he'
  change a y ≤ v (b,d) + z (b,c)
  linarith

theorem offset_product (hq : ∀ i, 0 < q.w i) (hr : ∀ i, 0 < r.w i)
    (hx : Offset X p q α E) (hy : Offset Y s r a e)
    (hm : Adapted (r.prod p) M) (hn : Adapted (q.prod s) N)
    (u : C × A → ℝ) (v : B × D → ℝ)
    (ha : ∀ x y i j, cross (X x) (Y y) M N i j ≠ 0 → α x + a y ≤ u i + v j) :
    E + e ≤ (r.prod p).mean u + (q.prod s).mean v := by
  obtain ⟨f,hi,ho⟩ := refine_order r.w
  obtain ⟨g,hj,ho'⟩ := refine_order q.w
  obtain ⟨U,σ,hu,hu',hd,ht⟩ := arbitrary_split hm u (key f p)
  obtain ⟨V,τ,hv,hv',hd',ht'⟩ := arbitrary_split hn v (key g s)
  refine le_trans (ordered_offset hq hr hx hy hi hj ho ho' hd ht hd' ht' _ _ ?_) (add_le_add hu hv)
  intro x y i j he
  rw [cross_mul] at he
  obtain ⟨i',_,he'⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨j',_,hh⟩ := exists_ne_zero_of_sum_ne_zero he'
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hh
  exact (ha x y i' j' hr).trans (add_le_add
    (hu' i i' (mul_ne_zero_iff.mp hl).1) (hv' j j' (mul_ne_zero_iff.mp hl).2))

#print axioms offset_product
end
end SmithMixed.Flag.Bridge.Overlap
