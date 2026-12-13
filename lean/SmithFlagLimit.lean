import SmithFlagDual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Rat

/-! Continuity through collisions of probability levels, without assuming
that the nearby flags preserve the limiting ties. -/
namespace SmithMixed.Flag
open Price Filter Topology Finset
noncomputable section

variable {K L E F : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {p : ∀ l, Law (A l)} {q : ℕ → ∀ l, A l → ℝ}
    {t : Chart E A} {c : E → K}

omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem eventual_order (h : ∀ l i, Tendsto (fun n => q n l i) atTop (𝓝 ((p l).w i))) :
    ∀ᶠ n in atTop, ∀ l i j, (p l).w i < (p l).w j → q n l i < q n l j := by
  refine eventually_all.mpr fun l => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hlt : (p l).w i < (p l).w j
  · exact (tendsto_order.1 (h l i)).2 _ ((exists_between hlt).choose_spec.1) |>.and
      ((tendsto_order.1 (h l j)).1 _ ((exists_between hlt).choose_spec.2)) |>.mono
      fun _ hh _ => hh.1.trans hh.2
  exact Eventually.of_forall fun _ h => (hlt h).elim

/-- Pointwise limits of balanced marginals are balanced even when
their levels merge. No strict positivity or rationality is used. -/
theorem limit_balance
    (hl : ∀ l i, Tendsto (fun n => q n l i) atTop (𝓝 ((p l).w i)))
    (hb : ∀ᶠ n in atTop, ∃ r : ∀ l, Law (A l),
      (∀ l i, (r l).w i = q n l i) ∧ FlagBalance t c r) :
    FlagBalance t c p := by
  intro M hM
  apply carries_iff.mpr
  intro z b h
  by_contra! hlt
  have hh : ∀ᶠ n in atTop, ∀ σ : ∀ l, Equiv.Perm (A l),
      (∀ l i, (p l).w (σ l i) = (p l).w i) →
      (∑ l, ∑ i, q n l i * z l (σ l i)) < b := by
    refine eventually_all.mpr fun σ => ?_
    by_cases hs : ∀ l i, (p l).w (σ l i) = (p l).w i
    · have he (l : L) : (∑ i, (p l).w i * z l (σ l i)) = (p l).mean (z l) := by
        simpa only [hs,Law.mean] using
          Equiv.sum_comp (σ l) (fun i => (p l).w i * z l i)
      have ht : Tendsto (fun n => ∑ l, ∑ i, q n l i * z l (σ l i)) atTop
          (𝓝 (∑ l, ∑ i, (p l).w i * z l (σ l i))) :=
        tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun i _ =>
          (hl l i).mul_const _
      simp only [he] at ht
      exact ((tendsto_order.1 ht).2 b hlt).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ h' => (hs h').elim
  obtain ⟨n,ho,⟨r,hr,hf⟩,hh'⟩ := ((eventual_order hl).and (hb.and hh)).exists
  choose N σ hs hz hd he using fun l => split (hM l) (z l) (q n l) (ho l)
  have ha (l : L) : Adapted (r l) (N l * M l) := by
    refine ⟨hd l,fun i j hij => ?_⟩
    rw [hr,hr]
    exact he l i j hij
  have ht := (hf _ ha).test (fun l i => z l (σ l i)) b (test_change h hz)
  simp only [Law.mean,hr] at ht
  exact (hh' σ hs).not_ge ht

/-- Simultaneous rational approximation preserving every rational linear
relation. Each evaluation on a fixed real uses only finitely many basis
coefficients. The maps need not preserve order on all reals at once. -/
theorem rational_maps :
    ∃ D : ℕ → (ℝ →ₗ[ℚ] ℚ), (∀ᶠ n in atTop, D n 1 = 1) ∧
      ∀ x : ℝ, Tendsto (fun n => (D n x : ℝ)) atTop (𝓝 x) := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  choose v _ _ hv using fun i => Rat.denseRange_cast.exists_seq_strictMono_tendsto
    Rat.cast_strictMono.monotone (B i)
  let F (n : ℕ) := B.constr ℚ (fun i => v i n)
  have ht (x : ℝ) : Tendsto (fun n => (F n x : ℝ)) atTop (𝓝 x) := by
    conv_rhs => rw [← B.linearCombination_repr x]
    simp only [F, Module.Basis.constr_apply,Finsupp.linearCombination_apply,Finsupp.sum,
      Rat.cast_sum,smul_eq_mul,Rat.cast_mul]
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]
    exact (hv i).const_mul _
  refine ⟨fun n => (F n 1)⁻¹ • F n,?_,fun x => ?_⟩
  · filter_upwards [(tendsto_order.1 (ht 1)).1 0 zero_lt_one] with n hn
    have hh : F n 1 ≠ 0 := by exact_mod_cast hn.ne'
    simp [hh]
  · simpa only [LinearMap.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_inv,inv_one,one_mul]
      using ((ht 1).inv₀ one_ne_zero).mul (ht x)

variable {D : ℕ → (ℝ →ₗ[ℚ] ℚ)} (h1 : ∀ᶠ n in atTop, D n 1 = 1)
    (hD : ∀ x : ℝ, Tendsto (fun n => (D n x : ℝ)) atTop (𝓝 x))

include h1 hD in
theorem approximate_law {J : Type} [Fintype J] (w : Law J) :
    ∀ᶠ n in atTop, ∃ w' : Law J, ∀ j, w'.w j = (D n (w.w j) : ℝ) := by
  have hn : ∀ᶠ n in atTop, ∀ j, 0 ≤ (D n (w.w j) : ℝ) := by
    refine eventually_all.mpr fun j => ?_
    rcases (w.nn j).eq_or_lt with he | hp
    · exact Eventually.of_forall fun _ => by simp [← he]
    exact ((tendsto_order.1 (hD _)).1 _ hp).mono fun _ h => h.le
  filter_upwards [h1,hn] with n hone h
  have ht : ∑ j, (D n (w.w j) : ℝ) = 1 := by
    rw [← Rat.cast_sum,← map_sum,w.total,hone,Rat.cast_one]
  exact ⟨⟨fun j => (D n (w.w j) : ℝ),h,ht⟩,fun _ => rfl⟩

theorem mapped_law {J : Type} [Fintype J] {I : Type} [Fintype I] (φ : ℝ →ₗ[ℚ] ℚ)
    {w w' : Law J} (hw : ∀ j, w'.w j = (φ (w.w j) : ℝ)) (f : J → I) (i : I) :
    (w'.map f).w i = (φ ((w.map f).w i) : ℝ) := by
  classical
  unfold Law.map
  rw [map_sum,Rat.cast_sum]
  exact sum_congr rfl fun j _ => by split <;> simp [hw]

def Rational (p : ∀ l, Law (A l)) : Prop :=
  ∀ l i, ∃ d : ℚ, (p l).w i = d

def At (φ : ℝ →ₗ[ℚ] ℚ) (p p' : ∀ l, Law (A l)) : Prop :=
  ∀ l i, (p' l).w i = (φ ((p l).w i) : ℝ)

include h1 hD in
omit [∀ l, DecidableEq (A l)] in
theorem eventual_carries {T : (∀ l, A l) → K} (h : Carries T p) :
    ∀ᶠ n in atTop, ∀ p', At (D n) p p' → Carries T p' := by
  obtain ⟨w,hm,hw⟩ := h
  filter_upwards [approximate_law h1 hD w] with n hn
  obtain ⟨w',he⟩ := hn
  refine fun p' hp' => ⟨w',fun l => ?_,fun x hx => hw _ ?_⟩
  · apply Law.ext_mean
    intro f
    unfold Law.mean
    refine sum_congr rfl fun i _ => ?_
    rw [mapped_law _ he,hm,hp']
  · apply (w.nn x).lt_of_ne
    intro hz
    rw [he,← hz,map_zero,Rat.cast_zero] at hx
    exact lt_irrefl _ hx

include h1 hD in
omit [∀ l, DecidableEq (A l)] in
theorem eventual_all_carries (p : ∀ l, Law (A l)) (K : Type) [Field K] :
    ∀ᶠ n in atTop, ∀ p', At (D n) p p' → ∀ T : (∀ l, A l) → K, Carries T p → Carries T p' := by
  classical
  let indicator := fun (s : Set (∀ l, A l)) x => if x ∈ s then (1:K) else 0
  have he (T : (∀ l, A l) → K) (q : ∀ l, Law (A l)) :
      Carries T q ↔ Carries (indicator {x | T x ≠ 0}) q := by
    simp [Carries,indicator]
  have hh : ∀ᶠ n in atTop, ∀ s, Carries (indicator s) p →
      ∀ p', At (D n) p p' → Carries (indicator s) p' := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : Carries (indicator s) p
    · exact (eventual_carries h1 hD h).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ h' => (h h').elim
  exact hh.mono fun _ hn p' hp T h => (he T p').mpr (hn _ ((he T p).mp h) p' hp)

include h1 hD in
omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem eventual_positive (hp : ∀ l i, 0 < (p l).w i) :
    ∀ᶠ n in atTop, ∃ p', At (D n) p p' ∧ Rational p' ∧
      (∀ l i, 0 < (p' l).w i) ∧ (∀ l i j, (p l).w i < (p l).w j → (p' l).w i < (p' l).w j) := by
  have he : ∀ᶠ n in atTop, ∀ l, ∃ w : Law (A l),
      ∀ i, w.w i = (D n ((p l).w i) : ℝ) :=
    eventually_all.mpr fun l => approximate_law h1 hD (p l)
  have hn : ∀ᶠ n in atTop, ∀ l i, 0 < (D n ((p l).w i) : ℝ) :=
    eventually_all.mpr fun l => eventually_all.mpr fun i => (tendsto_order.1 (hD _)).1 _ (hp l i)
  filter_upwards [he,hn,eventual_order (p := p) (q := fun n l i => (D n ((p l).w i) : ℝ))
    (fun l i => hD _)] with n he hn ho
  choose p' hq using he
  refine ⟨p',hq,fun l i => ⟨_,hq l i⟩,fun l i => ?_,fun l i j h => ?_⟩
  · rw [hq]
    exact hn l i
  · rw [hq,hq]
    exact ho l i j h

include h1 hD in
theorem eventual_balance (hp : ∀ l i, 0 < (p l).w i) (h : FlagBalance t c p) :
    ∀ᶠ n in atTop, ∃ p', At (D n) p p' ∧ Rational p' ∧
      (∀ l i, 0 < (p' l).w i) ∧ FlagBalance t c p' := by
  filter_upwards [eventual_positive h1 hD hp,eventual_all_carries h1 hD p K] with n he hh
  obtain ⟨p',hp',hr,hn,ho⟩ := he
  refine ⟨p',hp',hr,hn,fun M hM => hh _ hp' _ (h M fun l => ?_)⟩
  exact ⟨(hM l).1,fun i j hij =>
    le_of_not_gt fun h' => (ho l j i h').not_ge ((hM l).2 i j hij)⟩

variable {r : ∀ l, Law (B l)} {s : Chart F B} {d : F → K}

/-- The whole filtered product law for two fixed tables and arbitrary
positive real marginals follows from its positive rational case. Products
of levels are allowed to collide at the limit. -/
theorem rational_suffices
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : FlagBalance t c p) (hs : FlagBalance s d r)
    (hprod : ∀ p' r', Rational p' → Rational r' →
      (∀ l i, 0 < (p' l).w i) → (∀ l j, 0 < (r' l).w j) →
      FlagBalance t c p' → FlagBalance s d r' →
      FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (fun l => (p' l).prod (r' l))) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (fun l => (p l).prod (r l)) := by
  obtain ⟨φ,h1,hφ⟩ := rational_maps
  refine limit_balance (t := t.prod s) (c := fun u => c u.1 * d u.2)
    (p := fun l => (p l).prod (r l)) (q := fun n l x =>
    (φ n ((p l).w x.1) : ℝ) * (φ n ((r l).w x.2) : ℝ)) (fun l x => (hφ ((p l).w x.1)).mul (hφ ((r l).w x.2))) ?_
  filter_upwards [eventual_balance h1 hφ hp ht,eventual_balance h1 hφ hr hs] with n hu hv
  obtain ⟨p',hp',hrp,hnp,hu⟩ := hu
  obtain ⟨r',hr',hrr,hnr,hv⟩ := hv
  unfold At at hp' hr'
  refine ⟨fun l => (p' l).prod (r' l),?_,hprod p' r' hrp hrr hnp hnr hu hv⟩
  intro l x
  simp only [Law.prod,hp',hr']

include h1 hD in
theorem eventual_block (hp : ∀ l i, 0 < (p l).w i) (h : BlockBalance t c p) :
    ∀ᶠ n in atTop, ∃ p', At (D n) p p' ∧ Rational p' ∧
      (∀ l i, 0 < (p' l).w i) ∧ BlockBalance t c p' := by
  filter_upwards [eventual_positive h1 hD hp,eventual_all_carries h1 hD p K] with n he hh
  obtain ⟨p',hp',hr,hn,ho⟩ := he
  refine ⟨p',hp',hr,hn,fun M hM => hh _ hp' _ (h M fun l => ?_)⟩
  refine ⟨(hM l).1,fun i j hij => ?_⟩
  rcases lt_trichotomy ((p l).w i) ((p l).w j) with hl | h' | hl
  · exact ((ho l i j hl).ne ((hM l).2 i j hij)).elim
  · exact h'
  exact ((ho l j i hl).ne ((hM l).2 i j hij).symm).elim

/-- Rational reduction for separate pair blocks. Unlike a merged
product tie, each of these equalities persists under specialization. -/
theorem rational_pair_suffices
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j)
    (ht : BlockBalance t c p) (hs : BlockBalance s d r)
    (hprod : ∀ p' r', Rational p' → Rational r' →
      (∀ l i, 0 < (p' l).w i) → (∀ l j, 0 < (r' l).w j) →
      BlockBalance t c p' → BlockBalance s d r' → PairBalance t s c d p' r') :
    PairBalance t s c d p r := by
  obtain ⟨φ,h1,hφ⟩ := rational_maps
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  have he : Tendsto (fun n => ∑ l, ∑ i : A l × B l,
      ((φ n ((p l).w i.1) : ℝ) * (φ n ((r l).w i.2) : ℝ)) * z l i) atTop
      (𝓝 (∑ l, ((p l).prod (r l)).mean (z l))) := by
    exact tendsto_finsetSum _ fun l _ =>
      tendsto_finsetSum _ fun i _ => ((hφ _).mul (hφ _)).mul_const _
  refine ge_of_tendsto he ?_
  filter_upwards [eventual_block h1 hφ hp ht,eventual_block h1 hφ hr hs] with n hu hv
  obtain ⟨p',hp',hrp,hnp,hu⟩ := hu
  obtain ⟨r',hr',hrr,hnr,hv⟩ := hv
  unfold At at hp' hr'
  have hm (l : L) : PairBlock (p' l) (r' l) (M l) := by
    refine ⟨(hM l).1,fun i j hij => ?_⟩
    obtain ⟨h,h'⟩ := (hM l).2 i j hij
    simp only [hp',hr',h,h',and_self]
  simpa only [Law.mean,Law.prod,hp',hr'] using
    (hprod p' r' hrp hrr hnp hnr hu hv M hm).test z b hb

#print axioms limit_balance
#print axioms rational_maps
#print axioms eventual_balance
#print axioms rational_suffices
#print axioms rational_pair_suffices
end
end SmithMixed.Flag
