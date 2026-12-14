import SmithUniformBond
import SmithOrder

/-! Block repetition and limiting arguments with original passive labels
retained alongside the copy labels. The chart is shared by the family. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset Filter Topology
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}

open scoped Classical in
def union (t : Chart E A) (c : I → E → K) (M : ∀ l, Matrix (A l) (A l) K)
    (x : ∀ l, A l) : K :=
  if ∃ j, act t (c j) M x ≠ 0 then 1 else 0

omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, Fintype (A l)] in
theorem active {M : ∀ l, Matrix (A l) (A l) K} {x : ∀ l, A l} :
    union t c M x ≠ 0 ↔ ∃ j, act t (c j) M x ≠ 0 := by
  classical
  simp [union]

def Balanced (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K, (∀ l, Adapted (p l) (M l)) → Carries (union t c M) p

def Graded (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K, (∀ l, Block (p l) (M l)) → Carries (union t c M) p

def times (c : I → E → K) (d : J → F → K) (j : I × J) (e : E × F) :=
  c j.1 e.1 * d j.2 e.2

def Pairs (t : Chart E A) (s : Chart F B) (c : I → E → K) (d : J → F → K)
    (p : ∀ l, Law (A l)) (q : ∀ l, Law (B l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l × B l) (A l × B l) K, (∀ l, PairBlock (p l) (q l) (M l)) →
    Carries (union (t.prod s) (times c d) M) (paired p q)

theorem of_order {α : Type} [LinearOrder α] (a : ∀ l, A l → α)
    (h : ∀ M : ∀ l, Matrix (A l) (A l) K,
      (∀ l, (M l).det ≠ 0 ∧ ∀ i j, M l i j ≠ 0 → a l i ≤ a l j) →
      Carries (union t c M) p) : Balanced t c p := by
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  choose N σ hs hz hd he using fun l => arbitrary_split (hM l) (z l) (a l)
  have hc := h (fun l => N l * M l) (fun l => ⟨hd l,he l⟩)
  refine (hc.test (fun l i => z l (σ l i)) b ?_).trans (sum_le_sum fun l _ => hs l)
  intro x hx
  obtain ⟨j,hj⟩ := active.mp hx
  exact test_change (t := t) (c := c j) (fun y hy => hb y (active.mpr ⟨j,hy⟩)) hz x hj

theorem repeated {Y S : L → Type} [∀ l, Fintype (Y l)] [∀ l, Fintype (S l)]
    [∀ l, DecidableEq (Y l)] {r : ∀ l, Law (Y l)}
    (U : ∀ l, Copies (p l) (r l) (S l)) (hr : ∀ l i j, (r l).w i = (r l).w j)
    (h : Graded t c p) :
    Passive (fun j : I × Labels S Y => family U t j.2)
      (fun j => coeff U t (c j.1) j.2) r := by
  intro M hM z b hb
  have ha (l : L) : Adapted (r l) (M l) := ⟨hM l,fun i j _ => (hr l i j).le⟩
  choose N σ hs hz hd he using fun l => split (ha l) (z l) (U l).tag
    (fun i j hlt => ((hr l i j).not_lt hlt).elim)
  let w := fun l i => z l (σ l i)
  choose u hlow using fun l => (U l).exists_low (w l)
  have hc := h (fun l => (U l).cut (N l * M l) (u l))
    (fun l => (U l).cut_block (hd l) (he l) (u l))
  have hl (l : L) : (r l).mean (w l) = (r l).mean (z l) := by
    unfold w
    rw [← Law.mean_map,law_perm (r l) (σ l) (hs l)]
  refine (hc.test (fun l => w l ∘ (U l).pick (u l)) b ?_).trans
    (sum_le_sum fun l _ => (hlow l).trans_eq (hl l))
  intro x hx
  obtain ⟨j,hj⟩ := active.mp hx
  let y := fun l => (U l).pick (u l) (x l)
  apply test_change (hb (j,u,y)) hz y
  exact (family_at U t (c j) (fun l => N l * M l) u x).symm ▸ hj

variable [Fintype I] [Fintype J]

theorem rational (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l j, 0 < (q l).w j)
    (hp' : Rational p) (hq' : Rational q)
    (ht : Graded t c p) (hs : Graded s d q) :
    Pairs t s c d p q := by
  classical
  obtain ⟨Y,S,fY,fS,r,hr,⟨U⟩⟩ := enlarged_spaces hp' hp
  obtain ⟨Z,R,fZ,fR,u,hu,⟨V⟩⟩ := enlarged_spaces hq' hq
  have h := hprod (I × Labels S Y) (J × Labels R Z) E F Y Z _ _ _ _ r u hr hu
    (repeated U hr ht) (repeated V hu hs)
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  let w := fun l (x : Y l × Z l) => z l ((U l).base x.1,(V l).base x.2)
  have he := h (fun l => (U l).liftPair (V l) (M l))
    (fun l => (U l).lift_det (V l) (hM l)) w b
    (fun j x hx => hb _ (active.mpr ⟨(j.1.1,j.2.1),
      lift_nonzero U V hM j.1.2 j.2.2 x hx⟩))
  simpa only [w,paired,product_mean U V z] using he

variable {D : ℕ → (ℝ →ₗ[ℚ] ℚ)} (h1 : ∀ᶠ n in atTop, D n 1 = 1)
    (hD : ∀ x : ℝ, Tendsto (fun n => (D n x : ℝ)) atTop (𝓝 x))

include h1 hD in
omit [Fintype I] in
theorem approximate (hp : ∀ l i, 0 < (p l).w i) (h : Graded t c p) :
    ∀ᶠ n in atTop, ∃ p', At (D n) p p' ∧ Rational p' ∧
      (∀ l i, 0 < (p' l).w i) ∧ Graded t c p' := by
  filter_upwards [eventual_positive h1 hD hp,eventual_all_carries h1 hD p K] with n he hh
  obtain ⟨p',hp',hr,hn,ho⟩ := he
  refine ⟨p',hp',hr,hn,fun M hM => hh _ hp' _ (h M fun l => ?_)⟩
  refine ⟨(hM l).1,fun i j hij => ?_⟩
  rcases lt_trichotomy ((p l).w i) ((p l).w j) with hl | h' | hl
  · exact ((ho l i j hl).ne ((hM l).2 i j hij)).elim
  · exact h'
  exact ((ho l j i hl).ne ((hM l).2 i j hij).symm).elim

theorem pairs (hprod : UniformProduct K L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l j, 0 < (q l).w j)
    (ht : Graded t c p) (hs : Graded s d q) :
    Pairs t s c d p q := by
  obtain ⟨φ,h1,hφ⟩ := rational_maps
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  have he : Tendsto (fun n => ∑ l, ∑ i : A l × B l,
      ((φ n ((p l).w i.1) : ℝ) * (φ n ((q l).w i.2) : ℝ)) * z l i) atTop
      (𝓝 (∑ l, ((p l).prod (q l)).mean (z l))) := by
    exact tendsto_finsetSum _ fun l _ =>
      tendsto_finsetSum _ fun i _ => ((hφ _).mul (hφ _)).mul_const _
  refine ge_of_tendsto he ?_
  filter_upwards [approximate h1 hφ hp ht,approximate h1 hφ hq hs] with n hu hv
  obtain ⟨p',hp',hrp,hnp,hu⟩ := hu
  obtain ⟨q',hq',hrq,hnq,hv⟩ := hv
  unfold At at hp' hq'
  have hm (l : L) : PairBlock (p' l) (q' l) (M l) := by
    refine ⟨(hM l).1,fun i j hij => ?_⟩
    obtain ⟨h,h'⟩ := (hM l).2 i j hij
    simp only [hp',hq',h,h',and_self]
  simpa only [paired,Law.mean,Law.prod,hp',hq'] using
    (rational hprod hnp hnq hrp hrq hu hv M hm).test z b hb

#print axioms of_order
#print axioms repeated
#print axioms rational
#print axioms pairs
end
end SmithMixed.Flag.Joint
