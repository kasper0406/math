import ZoneReplay
namespace CycleSSSP.Branch
noncomputable section
variable {V : Type} {E F : Graph V} {D : V → ℝ} {C : V → Prop}
    {A H P X : Labels V} {v : V} {t B : ℝ}

/-- Prior to popping cost B, every strictly cheaper true trigger
has already been expanded, even in a run containing cost reversals. -/
theorem ordered (r : State E F P D C A H X) (p : Paid H X B)
    (w : Least (Walk E P) v t) (f : Fires E F D v t) (l : t < B) :
    Below X v t := by
  obtain ⟨z,a,h⟩ := cover r p w.1 l
  have c : C v := by
    exact Classical.byContradiction (fun b => r.pass _ _ a b (easier f h))
  obtain ⟨u,i,j⟩ := r.stop _ _ a c
  obtain ⟨y,e,g⟩ := p _ _ i (by linarith)
  exact ⟨y,e,g.trans (j.trans h)⟩

theorem band_order (r : State E F P D C A H X) (p : Paid H X B)
    (w : Least (Walk E P) v t) (f : Fires E F D v t)
    {lo span hi : ℝ} (early : t ≤ lo+span) (gap : lo+span < hi) (late : hi ≤ B)
    (exact_rows : ∀ x z, X x z → Upper E P x z) :
    X v t := by
  obtain ⟨y,e,h⟩ := ordered r p w f (early.trans_lt (gap.trans_le late))
  obtain ⟨u,a,b⟩ := exact_rows _ _ e
  exact (le_antisymm h ((w.2 _ a).trans b)) ▸ e

/-- A missing cycle arc with a cheap tail is sufficient. -/
theorem ring {x y : V} {w h : ℝ} (edge : E x y w) (miss : ¬ F x y w)
    (up : h ≤ D x) (next : h ≤ D y) (nn : 0 ≤ w) (cheap : t+w < h) :
    Fires E F D x t :=
  ⟨by linarith, y, w, edge, miss, by linarith⟩

/-- One high region remains high under a free traversal. -/
theorem closed {G : Graph V} (R : V → Prop) (h : ℝ)
    (nonneg : Nonneg G) (nonneg_seed : ∀ x z, A x z → 0 ≤ z)
    (high : ∀ x z, A x z → R x → h ≤ z)
    (no_entry : ∀ x y w, G x y w → R y → ¬ R x → h ≤ w)
    (w : Walk G A v t) : 0 ≤ t ∧ (R v → h ≤ t) := by
  induction w with
  | start a => exact ⟨nonneg_seed _ _ a,high _ _ a⟩
  | @step x y z b _ e ih =>
    have g := nonneg _ _ _ e
    refine ⟨by linarith [ih.1],fun c => ?_⟩
    by_cases q : R x
    · linarith [ih.2 q]
    · linarith [no_entry _ _ _ e c q,ih.1]

/-- A simultaneous full pass can only lower one additional layer. -/
theorem advance {L : V → ℕ} {j : ℕ} {h : ℝ}
    (nonneg : Nonneg E) (nonneg_seed : ∀ x z, A x z → 0 ≤ z)
    (high : ∀ x z, A x z → j < L x → h ≤ z)
    (span : ∀ x y w, E x y w → w < h → L y ≤ L x + 1)
    (x y : V) (w z : ℝ) (a : A x z) (e : E x y w) (far : j+1 < L y) :
    h ≤ z+w := by
  by_cases b : w < h
  · have g := span x y w e b
    linarith [nonneg _ _ _ e,high x z a (by omega)]
  · linarith [nonneg_seed x z a]

#print axioms ordered
#print axioms band_order
#print axioms ring
#print axioms closed
#print axioms advance
end
end CycleSSSP.Branch
