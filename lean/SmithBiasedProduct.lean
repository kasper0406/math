import SmithBiasedProbe

/-! Convex combinations of two-leg balanced slices give a certificate
against arbitrary filtered partners. Entries and dimensions are unrestricted. -/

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

variable [Fintype I]

def Section (l r : L) (t : Chart E A) (c : I → E → K) (k : ∀ i,A i → ℕ)
    (a : ∀ i,A i) (P : Law (A l)) (R : Law (A r)) :=
  Compatible (k l) P ∧ Compatible (k r) R ∧ (∀ i, 0 < R.w i) ∧ Realizes l r t c k a P R

def Slices (l r : L) (t : Chart E A) (c : I → E → K) (k : ∀ i,A i → ℕ)
    (p : ∀ i,Law (A i)) :=
  ∀ (u : ∀ i,A i → ℝ) (b : ℝ),
    (∀ a P R, Section l r t c k a P R →
      b ≤ P.mean (u l) + R.mean (u r) + ∑ i ∈ rest l r, u i (a i)) →
    b ≤ ∑ i, (p i).mean (u i)

theorem mixture {Z : Type} [Fintype Z] (h : l ≠ r) (v : Law Z) (x : Z → ∀ i,A i)
    (P : Z → Law (A l)) (R : Z → Law (A r))
    (hl : ∀ u, v.mean (fun j => (P j).mean u) = (p l).mean u)
    (hr : ∀ u, v.mean (fun j => (R j).mean u) = (p r).mean u)
    (hx : ∀ i ∈ rest l r, v.map (fun j => x j i) = p i)
    (hs : ∀ j, 0 < v.w j → Section l r t c k (x j) (P j) (R j)) :
    Slices l r t c k p := by
  intro u b hb
  have hh : v.mean (fun j => ∑ i ∈ rest l r,u i (x j i)) =
      ∑ i ∈ rest l r,(p i).mean (u i) := by
    simp only [Law.mean,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have he := v.mean_map (fun j => x j i) (u i)
    rw [hx i hi] at he
    exact he.symm
  have he := v.mean_mono (f := fun _ => b)
    (g := fun j => (P j).mean (u l) + (R j).mean (u r) + ∑ i ∈ rest l r, u i (x j i))
    (fun j hj => hb _ _ _ (hs _ hj))
  rw [v.mean_const,Law.mean_add,Law.mean_add,hl,hr,hh] at he
  rwa [sum_rest h]

set_option maxHeartbeats 600000 in
theorem product (h : l ≠ r) (hk : ∀ i, Function.Injective (k i))
    (ht : Slices l r t c k p) (hq : ∀ i, 0 < (q l).w i) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  obtain ⟨f,hi,ho⟩ := refine_order (q l).w
  let g := fun i => Bridge.key (k i) (q i)
  let G := Function.update g l (flipKey f (k l))
  apply of_order G
  intro W hW
  have hl (i j) (he : W l i j ≠ 0) : flipKey f (k l) i ≤ flipKey f (k l) j := by
    simpa only [G,Function.update_self] using (hW l).2 i j he
  have hr (m : L) (hn : m ≠ l) (i j) (he : W m i j ≠ 0) :
      Bridge.key (k m) (q m) i ≤ Bridge.key (k m) (q m) j := by
    simpa only [G,Function.update_of_ne hn] using (hW m).2 i j he
  apply carries_iff.mpr
  intro z b hb
  simp only [paired,Law.prod_mean]
  refine ht _ b ?_
  rintro a P R ⟨hP,hR,hp,hw⟩
  have hh := test_section (M := W) h hw hk hP hR hp hq hs hi ho (fun i => (hW i).1) hl hr hb
  simpa only [Law.prod_mean] using hh

#print axioms mixture
#print axioms product
end
end SmithMixed.Flag.Joint.Biased
