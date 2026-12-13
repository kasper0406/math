import SmithFlagRepeatModel
import SmithFlagRepeatLift

/-! Reduction from separate pair blocks with positive real marginals
to the uniform grouped product statement with a passive tensor factor. -/
namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

/-- Uniform tensorization stated as a support test on the active legs.
The passive coordinates of a product are pairs of the input labels. -/
def UniformProduct (K L : Type) [Field K] [Fintype L] : Prop :=
  ∀ (I J E F : Type) [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    (A B : L → Type) [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    (t : I → Chart E A) (s : J → Chart F B) (c : I → E → K) (d : J → F → K)
    (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l)),
    (∀ l i j, (p l).w i = (p l).w j) → (∀ l i j, (r l).w i = (r l).w j) →
    Passive t c p → Passive s d r →
    Passive (fun x : I × J => (t x.1).prod (s x.2))
      (fun x e => c x.1 e.1 * d x.2 e.2) (fun l => (p l).prod (r l))

variable {K L E F : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)}
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}

omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem enlarged_spaces (h : Rational p) (hp : ∀ l i, 0 < (p l).w i) :
    ∃ (Y S : L → Type) (_ : ∀ l, Fintype (Y l)) (_ : ∀ l, Fintype (S l))
      (q : ∀ l, Law (Y l)), (∀ l i j, (q l).w i = (q l).w j) ∧
        Nonempty (∀ l, Copies (p l) (q l) (S l)) := by
  obtain ⟨D,m,hd,hm,hw,hs,he⟩ := denominator p h hp
  choose Y S fY fS q hu hC using fun l => uniform_copies (m l) (hm l) hd (hw l) (hs l) (he l)
  exact ⟨Y,S,fY,fS,q,hu,⟨fun l => Classical.choice (hC l)⟩⟩

theorem rational_of_uniform (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (hp' : Rational p) (hr' : Rational r)
    (ht : BlockBalance t c p) (hs : BlockBalance s d r) :
    PairBalance t s c d p r := by
  classical
  obtain ⟨Y,S,fY,fS,q,hq,⟨U⟩⟩ := enlarged_spaces hp' hp
  obtain ⟨Z,R,fZ,fR,u,hu,⟨V⟩⟩ := enlarged_spaces hr' hr
  apply of_passive_product U V
  exact hprod (Labels S Y) (Labels R Z) E F Y Z
    (family U t) (family V s) (coeff U t c) (coeff V s d) q u hq hu
    (repeat_balance U hq ht) (repeat_balance V hu hs)

theorem pair_of_uniform (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : BlockBalance t c p) (hs : BlockBalance s d r) :
    PairBalance t s c d p r :=
  rational_pair_suffices hp hr ht hs (fun _ _ hp' hr' ha hb =>
    rational_of_uniform hprod ha hb hp' hr')

/-- For inputs bounded by their expected marginal log scores, only
the uniform tensorization theorem is needed as an external hypothesis. -/
theorem filtered_of_uniform (hprod : UniformProduct K L)
    {a : L → ℝ} (ha : ∀ l, 0 < a l)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (hs : ∀ e, height r a (tuple s e) ≤ target r a)
    (hc : FlagBalance t c p) (hd : FlagBalance s d r) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) :=
  of_pair_balance hp hr ha ht hs (pair_of_uniform hprod hp hr
    ((flag_iff_block hp ha ht c).mp hc)
    ((flag_iff_block hr ha hs d).mp hd))

#print axioms enlarged_spaces
#print axioms rational_of_uniform
#print axioms pair_of_uniform
#print axioms filtered_of_uniform
end
end SmithMixed.Flag
