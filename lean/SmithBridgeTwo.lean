import SmithBridgeChart

/-! Unrestricted product balance for two active legs, including
arbitrary passive families, all real laws and fields of any characteristic. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

def Test (t : I → Chart E A) (c : I → E → K) (p : ∀ i, Law (A i)) :=
  ∀ M : ∀ i, Matrix (A i) (A i) K, (∀ i, Adapted (p i) (M i)) →
    ∀ (z : ∀ i, A i → ℝ) (b : ℝ), (∀ j x, act (t j) (c j) M x ≠ 0 → b ≤ ∑ i, z i (x i)) →
      b ≤ ∑ i, (p i).mean (z i)

theorem Two.stable (h : Two l r) (ht : Test t c p) :
    Stable (fun i => flat l r (t i) (c i)) (p l) (p r) := by
  intro M N hm hn u v b hb
  obtain ⟨W,hl,hr⟩ := h.pair (T := fun i => Matrix (A i) (A i) K) M N
  obtain ⟨z,hz,hz'⟩ := h.pair (T := fun i => A i → ℝ) u v
  have hw (i : L) : Adapted (p i) (W i) := by
    rcases h.all i with hi | hi
    · subst i; rwa [hl]
    subst i; rwa [hr]
  have hs : b ≤ ∑ i, (p i).mean (z i) := by
    apply ht _ hw
    intro j x hx
    rw [h.sum,hz,hz']
    rw [← h.entry,hl,hr] at hx
    exact hb j _ _ hx
  rwa [h.sum,hz,hz'] at hs

theorem Two.mixed [Fintype I] [Fintype J] (h : Two l r)
    (ht : Test t c p) (hs : Test s d q) :
    Test (fun u : I × J => (t u.1).prod (s u.2)) (Joint.times c d) (paired p q) := by
  intro M hM z b hb
  rw [h.sum]
  unfold paired
  rw [← prod_swap (q l) (p l)]
  refine product (h.stable ht) (h.symm.stable hs) (swap_adapted (hM l)) (hM r) _ _ _ ?_
  intro i j a b he
  obtain ⟨x,hl,hr⟩ := h.pair (T := fun i => A i × B i) a.swap b
  have hm := h.cross (t i) (s j) (c i) (d j) M x
  rw [hl,hr,Prod.swap_swap] at hm
  have hh := hb (i,j) x (hm.symm.trans_ne he)
  rwa [h.sum,hl,hr] at hh

theorem test_iff [DecidableEq L] {T : Chart E A} :
    Test (fun _ : I => T) c p ↔ Joint.Balanced T c p := by
  constructor
  · intro ht M hm
    apply carries_iff.mpr
    intro z b hb
    exact ht _ hm _ _ fun j x hx => hb x (Joint.active.mpr ⟨j,hx⟩)
  intro h M hm z b hb
  apply (h M hm).test
  intro x hx
  obtain ⟨j,hj⟩ := Joint.active.mp hx
  exact hb j x hj

theorem Two.balanced [Fintype I] [Fintype J] [DecidableEq L]
    {T : Chart E A} {S : Chart F B} (h : Two l r)
    (ht : Joint.Balanced T c p) (hs : Joint.Balanced S d q) :
    Joint.Balanced (T.prod S) (Joint.times c d) (paired p q) :=
  test_iff.mp (h.mixed (test_iff.mpr ht) (test_iff.mpr hs))

theorem uniform_test (hp : ∀ i x y, (p i).w x = (p i).w y) (ht : Test t c p) :
    Passive t c p :=
  fun M hM => ht M fun i => ⟨hM i,fun x y _ => (hp i x y).le⟩

theorem Two.uniform (h : Two l r) (K : Type) [Field K] : UniformProduct K L := by
  intro I J E F _ _ _ _ A B _ _ _ _ t s c d p q hp hq ht hs
  have ht' : Test t c p := fun M hm => ht M fun i => (hm i).1
  have hs' : Test s d q := fun M hm => hs M fun i => (hm i).1
  apply uniform_test _ (h.mixed ht' hs')
  exact fun i x y => congrArg₂ (· * ·) (hp i x.1 y.1) (hq i x.2 y.2)

theorem two_of_card (h : Fintype.card L = 2) : ∃ l r : L, Two l r := by
  let e := (Fintype.equivFinOfCardEq h).symm
  refine ⟨e 0,e 1,e.injective.ne (by decide),fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp

theorem uniform_two (K L : Type) [Field K] [Fintype L] (h : Fintype.card L = 2) :
    UniformProduct K L := by
  obtain ⟨_,_,hh⟩ := two_of_card h
  exact hh.uniform K

#print axioms Two.mixed
#print axioms Two.balanced
#print axioms uniform_two
end
end SmithMixed.Flag.Bridge
