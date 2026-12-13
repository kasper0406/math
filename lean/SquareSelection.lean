import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact optimization behind the two limits in the square restriction problem.
The parameter space X represents spectral points. The continuous functions g and
h represent log(F(Y)/F(X)) and log F(Z). We keep the zero truncation from the
spectral cost formula, including before taking the limit. -/
namespace SquareSelection
open Set Filter Topology
noncomputable section

variable {X : Type*}

/-- The spectral formula for log overhead, prior to centering. -/
def cost (g h : X → ℝ) (n : ℕ) : ℝ :=
  max 0 (sSup (range fun x => (n : ℝ) * g x + h x))

def upper (g h : X → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  cost g h n - (n : ℝ) * η

def lower (g h : X → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * η - cost g (fun x => -h x) n

variable [TopologicalSpace X] [CompactSpace X]
variable {g h : X → ℝ} {η : ℝ}

/-- Once the bound holds strictly on the peak, some finite penalty
makes it hold strictly on the entire compact space. -/
theorem penalty (hg : Continuous g) (hh : Continuous h) (hle : ∀ x, g x ≤ η)
    {b : ℝ} (hb : ∀ x, g x = η → h x < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x, (n : ℝ) * (g x - η) + h x < b := by
  let U : ℕ → Set X := fun n => {x | (n : ℝ) * (g x - η) + h x < b}
  have hop : ∀ n, IsOpen (U n) := fun _ =>
    isOpen_lt ((continuous_const.mul (hg.sub continuous_const)).add hh) continuous_const
  have hm : Monotone U := by
    intro m n hmn x hx
    have hc : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonpos_right hc (sub_nonpos.mpr (hle x))) _) hx
  have cover : (univ : Set X) ⊆ ⋃ n, U n := by
    intro x _
    apply mem_iUnion.mpr
    rcases (hle x).eq_or_lt with he|hl
    · exact ⟨0, by simpa [U] using hb x he⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ((h x - b) / (η - g x))
      refine ⟨n, ?_⟩
      change (n : ℝ) * (g x - η) + h x < b
      linarith [(div_lt_iff₀ (sub_pos.mpr hl)).mp hn]
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hop cover
    (fun m n => ⟨max m n, hm (le_max_left m n), hm (le_max_right m n)⟩)
  exact ⟨N, fun _ hn x => hm hn (hN (mem_univ x))⟩

/-- The upper limit equals the maximum test value among peak points. -/
theorem upperLimit (hg : Continuous g) (hh : Continuous h)
    (hη : 0 < η) (hle : ∀ x, g x ≤ η)
    {p : X} (hp : g p = η) (hm : IsMaxOn h {x | g x = η} p) :
    Tendsto (upper g h η) atTop (𝓝 (h p)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hn⟩ := penalty hg hh hle (b := h p + ε)
    (fun x hx => lt_of_le_of_lt (isMaxOn_iff.mp hm x hx) (lt_add_of_pos_right _ hε))
  obtain ⟨M, hM⟩ := exists_nat_gt (-h p / η)
  refine ⟨max M N, fun n hmn => ?_⟩
  have hM' : (M : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left M N).trans hmn)
  have hhpos : 0 ≤ (n : ℝ)*η + h p := by
    linarith [(div_lt_iff₀ hη).mp (lt_of_lt_of_le hM hM')]
  let f : X → ℝ := fun x => (n : ℝ) * g x + h x
  have hf : Continuous f := (continuous_const.mul hg).add hh
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set X).Nonempty from ⟨p, mem_univ p⟩) hf.continuousOn
  have ht : IsGreatest (range f) (f x) := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact isMaxOn_univ_iff.mp hmax y
  have hpx : (n : ℝ)*η + h p ≤ f x := by
    simpa [f, hp] using isMaxOn_univ_iff.mp hmax p
  rw [Real.dist_eq]
  change |(max 0 (sSup (range f)) - (n : ℝ)*η) - h p| < ε
  rw [ht.csSup_eq, max_eq_right (hhpos.trans hpx), abs_of_nonneg (by linarith)]
  dsimp [f]
  linarith [hn n ((le_max_right M N).trans hmn) x]

/-- The lower limit equals the minimum test value among peak points. -/
theorem lowerLimit (hg : Continuous g) (hh : Continuous h)
    (hη : 0 < η) (hle : ∀ x, g x ≤ η)
    {p : X} (hp : g p = η) (hm : IsMinOn h {x | g x = η} p) :
    Tendsto (lower g h η) atTop (𝓝 (h p)) := by
  have ha := (upperLimit hg hh.neg hη hle hp hm.neg).neg
  unfold lower
  simpa only [upper, neg_sub, show -h = (fun x => -h x) from rfl, neg_neg] using ha

/-- Width of the two centered tests at one finite penalty scale. -/
def width (g h : X → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  upper g h η n - lower g h η n

/-- An individual test has vanishing limiting width precisely when all
peak points assign the same value to that test. -/
theorem vanishingWidth (hg : Continuous g) (hh : Continuous h)
    (hη : 0 < η) (hle : ∀ x, g x ≤ η) (hne : ∃ p, g p = η) :
    Tendsto (width g h η) atTop (𝓝 0) ↔
      ∀ x y, g x = η → g y = η → h x = h y := by
  have hc : IsCompact {x | g x = η} := (isClosed_eq hg continuous_const).isCompact
  obtain ⟨x, hx, hx'⟩ := hc.exists_isMinOn hne hh.continuousOn
  obtain ⟨y, hy, hy'⟩ := hc.exists_isMaxOn hne hh.continuousOn
  have hw : Tendsto (width g h η) atTop (𝓝 (h y - h x)) :=
    (upperLimit hg hh hη hle hy hy').sub (lowerLimit hg hh hη hle hx hx')
  constructor
  · intro h0 a b ha hb
    have eq := tendsto_nhds_unique hw h0
    linarith [isMinOn_iff.mp hx' a ha, isMinOn_iff.mp hx' b hb,
      isMaxOn_iff.mp hy' a ha, isMaxOn_iff.mp hy' b hb]
  · intro he
    rwa [he y x hy hx, sub_self] at hw

/-- For jointly separating continuous tests, the maximizer is unique iff
all the width sequences tend to zero. -/
theorem uniqueIff {I : Type*} (H : I → X → ℝ)
    (hg : Continuous g) (hh : ∀ i, Continuous (H i))
    (hη : 0 < η) (hle : ∀ x, g x ≤ η) (hne : ∃ p, g p = η)
    (sep : ∀ x y, (∀ i, H i x = H i y) → x = y) :
    (∃! p, g p = η) ↔ ∀ i, Tendsto (width g (H i) η) atTop (𝓝 0) := by
  constructor
  · rintro ⟨p, _, hu⟩ i
    apply (vanishingWidth hg (hh i) hη hle hne).mpr
    intro x y hx hy
    rw [hu x hx, hu y hy]
  · intro h0
    obtain ⟨p,hp⟩ := hne
    refine ⟨p, hp, fun y hy => sep y p (fun i => ?_)⟩
    exact (vanishingWidth hg (hh i) hη hle ⟨p,hp⟩).mp (h0 i) y p hy hp

/-- Every finite scale brackets every value on the peak. -/
theorem bracket (hg : Continuous g) (hh : Continuous h)
    {p : X} (hp : g p = η) (n : ℕ) :
    lower g h η n ≤ h p ∧ h p ≤ upper g h η n := by
  have hbound : ∀ k : X → ℝ, Continuous k → (n : ℝ)*η + k p ≤ cost g k n := by
    intro k hk
    have hb : BddAbove (range fun x => (n : ℝ) * g x + k x) := by
      rw [← image_univ]
      exact isCompact_univ.bddAbove_image ((continuous_const.mul hg).add hk).continuousOn
    apply le_trans _ (le_max_right _ _)
    exact le_csSup hb ⟨p, by simp only [hp]⟩
  unfold lower upper
  constructor <;> linarith [hbound h hh, hbound (fun x => -h x) hh.neg]

/-- Raising the penalty only tightens the upper bound. -/
theorem upperAntitone (hg : Continuous g) (hh : Continuous h)
    (hη : 0 < η) (hle : ∀ x, g x ≤ η) (hne : ∃ p, g p = η) :
    Antitone (upper g h η) := by
  intro m n hmn
  obtain ⟨p,hp⟩ := hne
  let f : ℕ → X → ℝ := fun j x => (j : ℝ) * g x + h x
  have hf (j : ℕ) : Continuous (f j) := (continuous_const.mul hg).add hh
  have hb : BddAbove (range (f m)) := by
    rw [← image_univ]
    exact isCompact_univ.bddAbove_image (hf m).continuousOn
  have hc : 0 ≤ cost g h m := le_max_left _ _
  have hnm : 0 ≤ (n : ℝ)-(m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have he : cost g h n ≤ cost g h m + ((n : ℝ) - m)*η := by
    refine max_le (add_nonneg hc (mul_nonneg hnm hη.le)) ?_
    apply csSup_le (show (range (f n)).Nonempty from ⟨f n p, p, rfl⟩)
    rintro _ ⟨x, rfl⟩
    have hx : f m x ≤ cost g h m := (le_csSup hb (mem_range_self x)).trans (le_max_right _ _)
    dsimp [f] at hx ⊢
    linarith [mul_le_mul_of_nonneg_left (hle x) hnm]
  unfold upper
  linarith

/-- The two bounds give nested intervals. -/
theorem nested (hg : Continuous g) (hh : Continuous h)
    (hη : 0 < η) (hle : ∀ x, g x ≤ η) (hne : ∃ p, g p = η)
    {m n : ℕ} (hmn : m ≤ n) :
    Icc (lower g h η n) (upper g h η n) ⊆ Icc (lower g h η m) (upper g h η m) := by
  rintro a ⟨ha,hb⟩
  refine ⟨?_, hb.trans (upperAntitone hg hh hη hle hne hmn)⟩
  have hneg := upperAntitone hg hh.neg hη hle hne hmn
  unfold upper at hneg
  unfold lower at ha ⊢
  change cost g (fun x => -h x) n - (n : ℝ)*η ≤
    cost g (fun x => -h x) m - (m : ℝ)*η at hneg
  linarith

#print axioms upperLimit
#print axioms lowerLimit
#print axioms vanishingWidth
#print axioms uniqueIff
#print axioms bracket
#print axioms nested
end
end SquareSelection
