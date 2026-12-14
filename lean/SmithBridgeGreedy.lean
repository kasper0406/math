import SmithBridgeTwo

/-! Simultaneous threshold cuts on one side. A single pivot order on
the middle grid works for all cost thresholds. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A B C I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I]

omit [DecidableEq A] in
theorem kernel_rows {T : Type} [Fintype T] (g : A → ℕ) (hi : Function.Injective g)
    (X : T → A → K) :
    ∃ G : A → A → K, Tri (fun i => ¬ Pivot g X i) G ∧
      (∀ i j, G i j ≠ 0 → g i ≤ g j) ∧
      ∀ i, ¬ Pivot g X i → ∀ t, ∑ j, G i j * X t j = 0 := by
  classical
  have row (i : A) : ∃ c : A → K, (∀ j, c j ≠ 0 → g i < g j) ∧
      (¬ Pivot g X i → ∀ t, ∑ j, c j * X t j = X t i) := by
    by_cases h : Pivot g X i
    · exact ⟨0,by simp,fun hn => (hn h).elim⟩
    obtain ⟨c,hc,he⟩ := dependent h
    exact ⟨c,hc,fun _ => he⟩
  choose c hc he using row
  let G := fun i j => (if i = j then 1 else 0) - c i j
  have ht (i j) (h : G i j ≠ 0) : g i ≤ g j := by
    by_cases hh : i = j
    · rw [hh]
    exact (hc i j (fun hn => h (by simp [G,hh,hn]))).le
  refine ⟨G,⟨g,hi,fun i _ => ⟨?_,ht i⟩⟩,ht,fun i h t => ?_⟩
  · have hh : c i i = 0 := by_contra fun hn => lt_irrefl _ (hc _ _ hn)
    simp [G,hh]
  simp [G,sub_mul,sum_sub_distrib,he i h t]

variable {p : Law A} {q : Law B} {r : Law C} {X : I → A → B → K}
    {f : C → ℕ} {M : Matrix (C × A) (C × A) K}

open scoped Classical in
def restricted (X : I → A → B → K) (M : Matrix (C × A) (C × A) K)
    (P : C × A → Prop) (i : I × (C × A)) (k : B × C) :=
  if P i.2 then part (X i.1) M i.2 k.swap else 0

theorem pivot_mass (h : Stable X p q) (hi : Function.Injective f)
    (ho : ∀ i j, r.w i < r.w j → f i < f j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (g : B × C → ℕ) (hg : Function.Injective g)
    (hgo : ∀ i j, q.w i.1 < q.w j.1 → g i < g j) (P : C × A → Prop) :
    mass (r.prod p) P ≤ mass (q.prod r) (Pivot g (restricted X M P)) := by
  obtain ⟨G,hG,hg',hz⟩ := kernel_rows g hg (restricted X M P)
  obtain ⟨S,F,hP,hF,hc,hw⟩ := expand h hi ho hd hm P
  have hh : mass (r.prod q) S + mass (q.prod r) (fun i => ¬ Pivot g (restricted X M P) i) ≤ 1 := by
    refine grid_bound r q hF hG hc (fun i _ k h => le_of_not_gt fun hlt =>
      (hgo k i hlt).not_ge (hg' _ _ h)) ?_
    intro i j hS hj
    obtain ⟨w,he⟩ := hw i hS
    rw [he,← Equiv.sum_comp (Equiv.prodComm B C)]
    simp only [combine,sum_mul,Equiv.prodComm_apply,Prod.swap_swap]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have ht := hz j hj (x.1,(i.1,x.2))
    refine Eq.trans ?_ (show w x * (∑ k, G j k * restricted X M P (x.1,(i.1,x.2)) k) = 0
      by rw [ht,mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp only [pieces,restricted]; ring
  rw [mass_not] at hh
  linarith

#print axioms pivot_mass
end
end SmithMixed.Flag.Bridge
