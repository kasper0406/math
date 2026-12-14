import SmithBridgeGreedy

/-! Earliest pivot times in an arbitrary order on a finite grid. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A B C I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I]

omit [DecidableEq A] in
theorem mass_full {p : Law A} (hp : ∀ i, 0 < p.w i) {P : A → Prop} (h : 1 ≤ mass p P)
    (i : A) : P i := by
  classical
  by_contra hn
  have hn' := mass_not p P
  have he : 0 < mass p (fun i => ¬ P i) := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => p.w j * ind (fun k => ¬P k) j)
      (fun j _ => mul_nonneg (p.nn _) (by unfold ind; split <;> simp)) (mem_univ i))
    simpa [ind,hn] using hp i
  linarith

variable {p : Law A} {q : Law B} {r : Law C} {X : I → A → B → K}
    {f : C → ℕ} {M : Matrix (C × A) (C × A) K}

theorem pivot_cost (hq : ∀ i, 0 < q.w i) (hr : ∀ i, 0 < r.w i)
    (h : Stable X p q) (hi : Function.Injective f)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (g : B × C → ℕ) (hg : Function.Injective g)
    (hgo : ∀ i j, q.w i.1 < q.w j.1 → g i < g j) (u : C × A → ℝ) :
    ∃ z, (q.prod r).mean z ≤ (r.prod p).mean u ∧
      ∀ i, Pivot g (restricted X M (fun j => u j ≤ z i)) i := by
  classical
  let R := univ.image u
  have hne : R.Nonempty := by
    obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero ((r.prod p).total.trans_ne one_ne_zero)
    exact ⟨u i,mem_image_of_mem u (mem_univ _)⟩
  let hit := fun i b => Pivot g (restricted X M (fun j => u j ≤ b)) i
  let W := fun i => R.filter (hit i)
  have he (i) : (W i).Nonempty := by
    refine ⟨R.max' hne,mem_filter.mpr ⟨R.max'_mem hne,?_⟩⟩
    apply mass_full (p := q.prod r) (P := Pivot g (restricted X M (fun j => u j ≤ R.max' hne)))
      (fun k => mul_pos (hq _) (hr _)) _ i
    refine le_trans ?_ (pivot_mass h hi ho hd hm g hg hgo _)
    have hu (j : C × A) : u j ≤ R.max' hne := le_max' R _ (mem_image_of_mem _ (mem_univ _))
    unfold mass ind
    simp only [hu,ite_true,Law.mean_const,le_refl]
  let z := fun i => (W i).min' (he i)
  refine ⟨z,?_,fun i => (mem_filter.mp ((W i).min'_mem _)).2⟩
  apply distribution
  intro b
  let P := fun i => ¬ b ≤ u i
  have hh := pivot_mass h hi ho hd hm g hg hgo P
  have hm' : mass (q.prod r) (Pivot g (restricted X M P)) ≤
      mass (q.prod r) (fun i => ¬ b ≤ z i) := by
    apply Law.mean_mono
    intro i _
    by_cases hP : Pivot g (restricted X M P) i
    · have hT : (R.filter (fun a => a < b)).Nonempty := by
        obtain ⟨w,hw,_⟩ := hP
        obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hw
        have hn := (mul_ne_zero_iff.mp hj).2
        unfold restricted at hn
        split at hn
        · rename_i h'
          exact ⟨u j.2,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),lt_of_not_ge h'⟩⟩
        contradiction
      let a := (R.filter (fun a => a < b)).max' hT
      have ha := mem_filter.mp ((R.filter (fun a => a < b)).max'_mem hT)
      have hu : (fun j => u j ≤ a) = P := by
        funext j
        exact propext ⟨fun h => (h.trans_lt ha.2).not_ge,fun h => le_max' (R.filter (fun v => v < b)) (u j)
          (mem_filter.mpr ⟨mem_image_of_mem u (mem_univ j),lt_of_not_ge h⟩)⟩
      have hx : hit i a := by unfold hit; rw [hu]; exact hP
      have hz : z i < b := (min'_le _ _ (mem_filter.mpr ⟨ha.1,hx⟩)).trans_lt ha.2
      simp [ind,hP,hz.not_ge]
    simp only [ind,hP,ite_false]
    split <;> simp
  unfold P at hh
  rw [mass_not] at hh hm'
  linarith

#print axioms pivot_cost
end
end SmithMixed.Flag.Bridge
