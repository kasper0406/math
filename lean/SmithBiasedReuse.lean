import SmithBiasedProduct

/-! No matrix test is needed if the leading slices can reproduce the
whole family of two-leg flattenings. In particular all other legs may
be independently encoded in a passive space. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}
    {l r : L} {k : ∀ i, A i → ℕ} {a : ∀ i,A i}
    {M : ∀ i, Matrix (A i × B i) (A i × B i) K}

theorem entry_cut (h : l ≠ r) (t : Chart E A) (c : E → K)
    (G : ∀ i, Matrix (A i) (A i) K) (x : ∀ i,A i)
    (hg : ∀ i ∈ rest l r, G i = 1) :
    value (flat l r t (cut l r t c x)) (G l) (G r) (x l) (x r) = act t c G x := by
  classical
  unfold value
  simp only [flat_first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_rest h]
  by_cases hh : Hit l r t x e
  · rw [prod_eq_one (fun i hi => by rw [hg i hi,hh i hi,Matrix.one_apply_eq])]
    simp only [cut,hh,ite_true,mul_ite,mul_zero,sum_ite_eq,mem_univ]
    ring
  have hz : ∃ i ∈ rest l r,t.ix i e ≠ x i := by
    by_contra! h
    exact hh h
  obtain ⟨i,hi,he⟩ := hz
  rw [prod_eq_zero hi (by rw [hg i hi,Matrix.one_apply_ne he.symm])]
  simp [cut,hh]

def pool (l r : L) (t : Chart E A) (c : I → E → K) (j : I × (∀ i,A i)) :=
  flat l r t (cut l r t (c j.1) j.2)

theorem pool_stable (h : l ≠ r) (ht : Balanced t c p) : Stable (pool l r t c) (p l) (p r) := by
  intro M N hm hn u v b hb
  obtain ⟨W,hl,hr,hw⟩ := replaceTwo (V := fun i => Matrix (A i) (A i) K) h (fun _ => 1) M N
  obtain ⟨z,hz,hz',hh⟩ := replaceTwo (V := fun i => A i → ℝ) h (fun _ _ => 0) u v
  have ha (i : L) : Adapted (p i) (W i) := by
    rcases cover_rest l r i with hi | hi | hi
    · subst i; rwa [hl]
    · subst i; rwa [hr]
    rw [hw i hi]
    exact (block_identity _).adapted
  have ht' : b ≤ ∑ i, (p i).mean (z i) := by
    apply (ht _ ha).test
    intro x hx
    obtain ⟨j,hj⟩ := active.mp hx
    rw [sum_rest h,hz,hz',sum_eq_zero (fun i hi => by rw [hh i hi]),add_zero]
    rw [← entry_cut h _ _ _ _ hw,hl,hr] at hj
    exact hb (j,x) _ _ hj
  rwa [sum_rest h,hz,hz',sum_eq_zero (fun i hi => by rw [hh i hi, Law.mean_const]),add_zero] at ht'

variable [Fintype I]

def Reuse (l r : L) (t : Chart E A) (c : I → E → K) (k : ∀ i,A i → ℕ) (x : ∀ i,A i) :=
  ∀ j, ∃ w, Leading l r t (mix c w) k x ∧ sectionMatrix l r t c x w = pool l r t c j

theorem reuse_realizes (h : l ≠ r) (ht : Balanced t c p) (hr : Reuse l r t c k a) :
    Realizes l r t c k a (p l) (p r) := by
  choose w hw he using hr
  refine ⟨_,inferInstance,w,hw,?_⟩
  rw [show (fun j => sectionMatrix l r t c a (w j)) = pool l r t c from funext he]
  exact pool_stable h ht

theorem reuse_product (h : l ≠ r) (hk : ∀ i, Function.Injective (k i))
    (hl : Compatible (k l) (p l)) (hr : Compatible (k r) (p r))
    (ht : Balanced t c p) (hu : ∀ x, Reuse l r t c k x)
    (hp : ∀ i, 0 < (p r).w i) (hq : ∀ i, 0 < (q l).w i) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  obtain ⟨v,hv,_⟩ := ht (fun _ => 1) (fun i => (block_identity _).adapted)
  exact product h hk (mixture h v id (fun _ => p l) (fun _ => p r)
    (fun _ => v.mean_const _) (fun _ => v.mean_const _) (fun i _ => hv i)
    (fun j _ => ⟨hl,hr,hp,reuse_realizes h ht (hu j)⟩)) hq hs

#print axioms pool_stable
#print axioms reuse_product
end
end SmithMixed.Flag.Joint.Biased
