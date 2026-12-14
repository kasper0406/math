import SmithGaugeExtension
import Mathlib.RingTheory.Valuation.Quotient

/-! A valued field of bounded sequences modulo ultrafilter null sequences.
We use the hyperfilter on the naturals. No completeness or density
hypothesis on the coefficient field is required. -/
namespace SmithGauge.Ultra
open Filter Topology
open scoped NNReal
noncomputable section

def U : Filter ℕ := (hyperfilter ℕ).toFilter

instance : U.NeBot := Ultrafilter.neBot _
theorem refines : U ≤ atTop := Nat.hyperfilter_le_atTop

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

def bounded : Subring (ℕ → K) where
  carrier := {x | ∃ b : ℝ≥0, ∀ n, v (x n) ≤ b}
  zero_mem' := ⟨0,fun _ => (map_zero v).le⟩
  one_mem' := ⟨1,fun _ => (map_one v).le⟩
  neg_mem' := by
    rintro x ⟨b,hb⟩
    exact ⟨b,fun n => (v.map_neg _).le.trans (hb n)⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun n => (v.map_add _ _).trans (max_le_max (ha n) (hb n))⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun n => (map_mul v _ _).le.trans (mul_le_mul' (ha n) (hb n))⟩

abbrev Seq := ↥(bounded v)

def atN (n : ℕ) : Seq v →+* K where
  toFun x := x.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def const : K →+* Seq v where
  toFun x := ⟨fun _ => x,v x,fun _ => le_rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem atN_const (n : ℕ) (x : K) : atN v n (const v x) = x := rfl

theorem limit_exists (x : Seq v) : ∃ a : ℝ≥0, Tendsto (fun n => v (atN v n x)) U (𝓝 a) := by
  obtain ⟨b,hb⟩ := x.property
  have he : Set.Icc (0:ℝ≥0) b ∈ (hyperfilter ℕ).map (fun n => v (atN v n x)) := by
    change ∀ᶠ n in U, v (atN v n x) ∈ Set.Icc (0:ℝ≥0) b
    exact Filter.Eventually.of_forall fun n => ⟨zero_le,hb n⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  exact ⟨a,ha⟩

def val : Valuation (Seq v) ℝ≥0 where
  toFun x := (limit_exists v x).choose
  map_zero' := by
    apply tendsto_nhds_unique (limit_exists v 0).choose_spec
    simp
  map_one' := by
    apply tendsto_nhds_unique (limit_exists v 1).choose_spec
    simp
  map_mul' x y := by
    apply tendsto_nhds_unique (limit_exists v (x*y)).choose_spec
    simpa only [map_mul] using (limit_exists v x).choose_spec.mul (limit_exists v y).choose_spec
  map_add_le_max' x y := le_of_tendsto_of_tendsto
    (limit_exists v (x+y)).choose_spec
    ((limit_exists v x).choose_spec.max (limit_exists v y).choose_spec)
    (Eventually.of_forall fun n => v.map_add _ _)

theorem tends (x : Seq v) : Tendsto (fun n => v (atN v n x)) U (𝓝 (val v x)) :=
  (limit_exists v x).choose_spec

theorem eventually_zero {x : Seq v} (h : ∀ᶠ n in U, atN v n x = 0) : x ∈ (val v).supp := by
  apply tendsto_nhds_unique (tends v x)
  exact tendsto_const_nhds.congr' (h.mono fun n hn => by simp [hn])

theorem invertible {x : Seq v} {a : ℝ≥0} (ha : 0 < a) (h : ∀ n, a ≤ v (atN v n x)) :
    IsUnit x := by
  let y : Seq v := ⟨fun n => (atN v n x)⁻¹,a⁻¹,fun n => by
    rw [map_inv₀]
    exact inv_anti₀ ha (h n)⟩
  apply IsUnit.of_mul_eq_one y
  apply Subtype.ext
  funext n
  exact mul_inv_cancel₀ (v.ne_zero_iff.mp (ha.trans_le (h n)).ne')

instance : (val v).supp.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_,fun J x hJ hx hj => ?_⟩
  · exact show val v 1 ≠ 0 by simp
  have hp : 0 < val v x := pos_iff_ne_zero.mpr hx
  obtain ⟨a,ha,hl⟩ := exists_between hp
  let y : Seq v := ⟨fun n => if a < v (atN v n x) then (atN v n x)⁻¹ else 0,
    a⁻¹,fun n => by
      dsimp only
      split
      · rw [map_inv₀]; exact inv_anti₀ ha (by assumption : a < _).le
      · rw [map_zero]; exact zero_le⟩
  have he : 1 - y*x ∈ (val v).supp := by
    apply eventually_zero
    filter_upwards [(tends v x).eventually (lt_mem_nhds hl)] with n hn
    rw [map_sub,map_one,map_mul]
    change 1 - (if a < v (atN v n x) then _ else _) * _ = 0
    rw [ite_eq_left hn,inv_mul_cancel₀ (v.ne_zero_iff.mp (ha.trans hn).ne'),sub_self]
  simpa using J.add_mem (hJ he) (J.mul_mem_left y hj)

abbrev Ext := (Seq v) ⧸ (val v).supp

instance : Field (Ext v) := Ideal.Quotient.field _

def proj : Seq v →+* Ext v := Ideal.Quotient.mk _
def emb : K →+* Ext v := (proj v).comp (const v)
def norm : Valuation (Ext v) ℝ≥0 := (val v).onQuot le_rfl

@[simp] theorem norm_proj (x : Seq v) : norm v (proj v x) = val v x := rfl

theorem isometry (x : K) : norm v (emb v x) = v x :=
  tendsto_nhds_unique (tends v (const v x)) tendsto_const_nhds

theorem proj_eq {x y : Seq v} (h : ∀ᶠ n in U, atN v n x = atN v n y) :
    proj v x = proj v y := by
  apply Ideal.Quotient.eq.mpr
  apply eventually_zero
  exact h.mono fun n hn => by rw [map_sub,hn,sub_self]

#print axioms norm
#print axioms isometry
end
end SmithGauge.Ultra
