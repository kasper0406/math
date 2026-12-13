import SmithEdge
import SmithReductionSort
import SmithTangent
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Tangents, right minima and assembling variations at incident vertices. -/
namespace SmithChart
open SmithVariation Filter Finset
open scoped NNReal Topology
noncomputable section

/-- A supporting right derivative between zero and one. -/
def Regular (f : ℝ → ℝ) : Prop :=
  DifferentiableWithinAt ℝ f (Set.Ici 0) 0 ∧ SmithVariation.slope f ≤ f 1 - f 0

/-- Nonzero coefficient tables have a supporting right derivative without
any genericity condition on their weights. -/
theorem regularMax {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℝ≥0)
    (c : I → J → ℝ) (hw : ∃ i j, 0 < w i j) :
    Regular (logMax w c) := by
  classical
  obtain ⟨i,j,hij⟩ := hw
  obtain ⟨⟨a,b⟩,_,hm⟩ := exists_max_image (univ : Finset (I × J))
    (Function.uncurry w) ⟨(i,j),mem_univ _⟩
  have hu : ∀ x y, w x y ≤ w a b := fun x y => hm (x,y) (mem_univ _)
  have hD := hij.trans_le (hu i j)
  let T := univ.filter (fun z : I × J => w z.1 z.2 = w a b)
  obtain ⟨⟨x,y⟩,hxy,hc⟩ := exists_max_image T (Function.uncurry c)
    ⟨(a,b),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hxy' : w x y = w a b := (mem_filter.mp hxy).2
  have hg : IsGreatest {r | ∃ i j, w i j = w a b ∧ c i j = r} (c x y) := by
    refine ⟨⟨x,y,hxy',rfl⟩,?_⟩
    rintro r ⟨u,v,h,rfl⟩
    exact hc (u,v) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hd := rightSlope w c hD hu hg
  refine ⟨hd.differentiableWithinAt,?_⟩
  rw [SmithVariation.slope, hd.derivWithin (uniqueDiffWithinAt_Ici _),
    (existsSlope w c hD hu ⟨a,b,rfl⟩).1, le_sub_iff_add_le]
  let R := {z | ∃ i j, 0 < w i j ∧ Real.log (w i j) + 1 * c i j = z}
  have hf : R.Finite := (Set.finite_range (fun z : I × J =>
    Real.log (w z.1 z.2) + 1 * c z.1 z.2)).subset (by
      rintro r ⟨u,v,_,rfl⟩
      exact ⟨(u,v),rfl⟩)
  exact le_csSup hf.bddAbove ⟨x,y,hxy'.symm ▸ hD, by rw [hxy', one_mul, add_comm]⟩

theorem minSlope {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Set.Ici 0) 0)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, f 0 ≤ f t) : 0 ≤ d := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Set.Ici_sdiff_left] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t hp hu
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm t ⟨le_of_lt hp,le_of_lt hu⟩)) (sub_nonneg.mpr (le_of_lt hp))

open SmithEdge SmithReductionSort

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem regularEdge (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (hn : 0 < n) {p : ℝ} (hp : 0 < p) (a b : Fin n → ℝ) :
    Regular (edge n p (path v M a b)) := by
  obtain ⟨d,A,B,hd,hs,hA,hB,rfl⟩ := exists_sorted v M hm
  let F := path v (present v A d B) a b
  obtain ⟨_,hD,he⟩ := valid v d hd hs A B hA hB a b
  have h0 : F 0 = fun _ => 0 := by simp [F, path]
  refine ⟨(edgeDeriv hn hp F _ hD he).differentiableWithinAt,
    SmithTangent.tangent hn hp F _ (ordered v d hd hs) hD h0 he ?_⟩
  intro k hk
  by_cases hz : k = 0
  · subst k
    simp [h0,SmithVariation.slope]
  · have hh := SmithMax.exists_max_minor v k A d B hA hB (SmithPrefix.front hk)
      (SmithPrefix.best v d hd hs hk)
    obtain ⟨i,j,hij⟩ := hh.2
    have hu := SmithReduction.prodPos v d hd (SmithPrefix.front hk).val
    suffices Regular (F k) from this.2
    unfold F path
    rw [ite_eq_right hz]
    exact regularMax _ _ ⟨i,j,hij.symm ▸ hu⟩

/-- Two-sided first variation for every nonsingular square bond over
a real-valued nonarchimedean field. No chosen Smith data are required. -/
theorem derivative (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (hn : 0 < n) {p : ℝ} (hp : 0 < p) (a b : Fin n → ℝ) :
    SmithVariation.slope (edge n p (path v M a b)) =
      SmithVariation.slope (edge n p (path v M a 0)) +
      SmithVariation.slope (edge n p (path v M 0 b)) := by
  obtain ⟨d,A,B,hd,hs,hA,hB,rfl⟩ := exists_sorted v M hm
  exact twoEnded v d hd hs A B hA hB hn hp a b

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- At one vertex count its own coefficient cost and just the incident
edge terms, moving one endpoint and holding the other endpoint fixed. -/
def localCost (src dst : E → V) (f : V → ℝ → ℝ) (L R : E → ℝ → ℝ)
    (x : V) (t : ℝ) : ℝ :=
  f x t + (∑ e, if src e = x then L e t else 0) +
    (∑ e, if dst e = x then R e t else 0)

def total (f : V → ℝ → ℝ) (g : E → ℝ → ℝ) (t : ℝ) := (∑ x, f x t) + ∑ e, g e t

omit [Fintype V] in
private theorem localDeriv (src dst : E → V) (f : V → ℝ → ℝ) (L R : E → ℝ → ℝ)
    (x : V) (hf : ∀ i, Regular (f i)) (hl : ∀ e, Regular (L e)) (hr : ∀ e, Regular (R e)) :
    HasDerivWithinAt (localCost src dst f L R x)
      (localCost src dst (fun i _ => SmithVariation.slope (f i))
        (fun i _ => SmithVariation.slope (L i)) (fun i _ => SmithVariation.slope (R i)) x 0)
      (Set.Ici 0) 0 := by
  unfold localCost
  refine (((hf x).1.hasDerivWithinAt.add (HasDerivWithinAt.fun_sum ?_)).add
    (HasDerivWithinAt.fun_sum ?_))
  · intro e _
    by_cases h : src e = x
    · simp only [h, ite_true]
      exact (hl e).1.hasDerivWithinAt
    · simp only [ite_eq_right h]
      exact hasDerivWithinAt_const _ _ _
  · intro e _
    by_cases h : dst e = x
    · simp only [h, ite_true]
      exact (hr e).1.hasDerivWithinAt
    · simp only [ite_eq_right h]
      exact hasDerivWithinAt_const _ _ _

/-- Assembly only needs the derivative identity on individual bonds. -/
theorem assemble (src dst : E → V) (f : V → ℝ → ℝ) (g L R : E → ℝ → ℝ)
    (hf : ∀ i, Regular (f i)) (hg : ∀ e, Regular (g e))
    (hl : ∀ e, Regular (L e)) (hr : ∀ e, Regular (R e))
    (hs : ∀ e, SmithVariation.slope (g e) =
      SmithVariation.slope (L e) + SmithVariation.slope (R e))
    (hm : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 →
      localCost src dst f L R x 0 ≤ localCost src dst f L R x t) :
    total f g 0 ≤ total f g 1 := by
  have ht := sum_nonneg (s := univ) (fun x _ =>
    minSlope (localDeriv src dst f L R x hf hl hr) (hm x))
  unfold localCost at ht
  simp only [sum_add_distrib] at ht
  rw [sum_comm (s := univ) (t := univ) (f := fun x e =>
      if src e = x then SmithVariation.slope (L e) else 0),
    sum_comm (s := univ) (t := univ) (f := fun x e =>
      if dst e = x then SmithVariation.slope (R e) else 0)] at ht
  simp only [sum_ite_eq, mem_univ, ite_true] at ht
  have hu := sum_le_sum (s := univ) (fun i _ => (hf i).2)
  have hw := sum_le_sum (s := univ) (fun e _ => (hg e).2)
  simp only [hs, sum_add_distrib, sum_sub_distrib] at hw hu
  unfold total
  linarith

/-- The vertex part of one common log-length chart. Each coefficient
has its original magnitude and an affine log change. -/
def site {C : Type*} (w : C → K) (z : C → ℝ) :=
  logMax (fun i (_ : Unit) => v (w i)) (fun i _ => z i)

/-- Local minimality along the incident directions suffices to bound the
joint change. These inputs describe a single simultaneous chart, with
finite nonzero coefficient tables and nonsingular bonds. For a tree
the two incident endpoints of each edge are distinct. -/
theorem chartMinimum (src dst : E → V)
    {C : V → Type*} [∀ x, Fintype (C x)]
    (w : ∀ x, C x → K) (hw : ∀ x, ∃ i, w x i ≠ 0) (z : ∀ x, C x → ℝ)
    (r : E → ℕ) (hn : ∀ e, 0 < r e) (p : E → ℝ) (hp : ∀ e, 0 < p e)
    (M : ∀ e, Matrix (Fin (r e)) (Fin (r e)) K) (hm : ∀ e, (M e).det ≠ 0)
    (a b : ∀ e, Fin (r e) → ℝ) :
    let f := fun x => site v (w x) (z x)
    let bond := fun e u u' => edge (r e) (p e) (path v (M e) u u')
    let L := fun e => bond e (a e) 0
    let R := fun e => bond e 0 (b e)
    let g := fun e => bond e (a e) (b e)
    (∀ x t, t ∈ Set.Icc (0:ℝ) 1 →
      localCost src dst f L R x 0 ≤ localCost src dst f L R x t) →
    total f g 0 ≤ total f g 1 := by
  intro f bond L R g
  apply assemble src dst f g L R
  · intro x
    obtain ⟨i,hi⟩ := hw x
    exact regularMax _ _ ⟨i,(),v.pos_iff.mpr hi⟩
  · exact fun e => regularEdge v (M e) (hm e) (hn e) (hp e) _ _
  · exact fun e => regularEdge v (M e) (hm e) (hn e) (hp e) _ _
  · exact fun e => regularEdge v (M e) (hm e) (hn e) (hp e) _ _
  · exact fun e => derivative v (M e) (hm e) (hn e) (hp e) _ _

#print axioms regularMax
#print axioms regularEdge
#print axioms derivative
#print axioms assemble
#print axioms chartMinimum
end
end SmithChart
