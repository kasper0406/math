import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A round elimination lemma for affine comparisons of real edge lengths. -/
noncomputable section
open Filter Topology
namespace Batches
variable {E F : Type} {b Q r : ℕ}

abbrev Vec (E : Type) := E → ℝ
abbrev Probe (E : Type) := Vec E →ᵃ[ℝ] ℝ
abbrev Row (b : ℕ) (E : Type) := E × Fin b × Bool
abbrev Choice (b : ℕ) (E : Type) := E → Fin b → Bool

def compress (x : Vec (Row b E)) : Vec E :=
  fun e => ∑ i, min (x (e,i,false)) (x (e,i,true))

def selected (σ : Choice b E) (x : Vec (Row b E)) (e : E) : ℝ :=
  ∑ i, x (e,i,σ e i)

def K (σ : Choice b E) (x : Vec (Row b E)) : Prop := ∃ c : ℝ, ∀ e, selected σ x e = c

def bad (q : Probe (Row b E)) (σ : Choice b E) : Prop :=
  (∃ x, q x ≠ 0) ∧ ∀ x, K σ x → q x = 0

def active (q : Probe (Row b E)) (e : E) : Prop :=
  ∃ x, q x ≠ 0 ∧ ∀ p : Row b E, p.1 ≠ e → x p = 0

theorem bad_zero {q : Probe (Row b E)} {σ : Choice b E} (hs : bad q σ) : q 0 = 0 :=
  hs.2 _ ⟨0,by intro e; simp [selected]⟩

theorem lin_apply {q : Probe (Row b E)} {σ : Choice b E} (hs : bad q σ) (x : Vec (Row b E)) :
    q.linear x = q x := by
  have add : q (x + 0) = q.linear x + q 0 := q.map_vadd 0 x
  simpa [bad_zero hs] using add.symm

theorem exists_active [Fintype E] {q : Probe (Row b E)} {σ : Choice b E}
    (hs : bad q σ) (x : Vec (Row b E)) (hx : q x ≠ 0) :
    ∃ e, active q e ∧ ∃ p : Row b E, p.1 = e ∧ x p ≠ 0 := by
  classical
  let row : E → Vec (Row b E) := fun e p => if p.1 = e then x p else 0
  have sum : ∑ e, row e = x := by
    funext p
    simp [Finset.sum_apply,row]
  have ne : ∃ e, q (row e) ≠ 0 := by
    by_contra! h
    apply hx
    rw [← lin_apply hs, ← sum, map_sum]
    exact Finset.sum_eq_zero fun e _ => (lin_apply hs _).trans (h e)
  obtain ⟨e,he⟩ := ne
  refine ⟨e,⟨row e,he,fun p hn => by simp [row,hn]⟩,?_⟩
  by_contra! h
  have hz : row e = 0 := by
    funext p
    by_cases hp : p.1 = e
    · simp [row,hp,h p hp]
    · simp [row,hp]
  exact he (hz ▸ bad_zero hs)

theorem active_pair [Fintype E] {q : Probe (Row b E)} {σ : Choice b E}
    (hs : bad q σ) : ∃ e f, e ≠ f ∧ active q e ∧ active q f := by
  classical
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨e,he,_⟩ := exists_active hs x hx
  obtain ⟨z,hz,sz⟩ := he
  let u : Vec (Row b E) := fun p =>
    if p.1 = e then z p else z (e,p.2.1,σ e p.2.1)
  have ku : K σ u := by
    refine ⟨selected σ z e,fun f => ?_⟩
    by_cases h : f = e <;> simp [selected,u,h]
  have ne : q (z-u) ≠ 0 := by
    rw [← lin_apply hs, map_sub, lin_apply hs, lin_apply hs, hs.2 _ ku, sub_zero]
    exact hz
  obtain ⟨f,hf,p,ep,hp⟩ := exists_active hs _ ne
  refine ⟨e,f,?_,⟨z,hz,sz⟩,hf⟩
  intro eq
  apply hp
  simp [u,ep,eq]

theorem bad_unique {σ τ : Choice b E} {q : Probe (Row b E)} {e : E}
    (hs : bad q σ) (ht : bad q τ) (ha : active q e) : σ e = τ e := by
  classical
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  obtain ⟨x,hx,supp⟩ := ha
  let u : Vec (Row b E) := fun p =>
    if p.1 = e then (if p.2.1 = j then
      (if p.2.2 = σ e j then selected σ x e else 0) else 0) else 0
  have us (f : E) : selected σ u f = selected σ x f := by
    by_cases he : f = e
    · simp [selected,u,he]
    · have h0 (i : Fin b) : x (f,i,σ f i) = 0 := supp _ he
      simp [selected,u,he,h0]
  have ut : K τ u := by
    refine ⟨0,fun f => ?_⟩
    by_cases he : f = e <;> simp [selected,u,he,Ne.symm hj]
  have ks : K σ (x-u) := by
    refine ⟨0,fun f => ?_⟩
    simp only [selected, Pi.sub_apply, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (us f).symm
  have he := hs.2 _ ks
  rw [← lin_apply hs,map_sub,lin_apply hs,lin_apply hs,ht.2 _ ut,sub_zero] at he
  exact hx he

theorem move {x z : Vec (Row b E)} {σ : Choice b E} (hx : K σ x) (hz : K σ z)
    (t : ℝ) : K σ (t • z + x) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨c,hc⟩ := hz
  refine ⟨t*c+a,fun e => ?_⟩
  simp only [selected, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change t * selected σ z e + selected σ x e = t*c+a
  rw [ha,hc]

theorem small_step [Fintype E] {x : Vec E} {P : Vec E → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) (z : Vec E) : ∃ t : ℝ, 0 < t ∧ P (t • z + x) := by
  have c : Continuous (fun t : ℝ => t • z + x) :=
    (continuous_id.smul continuous_const).add continuous_const
  have ht : Tendsto (fun t : ℝ => t • z + x) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (c.tendsto 0)
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually h)).exists

/-- Move a feasible point in the kernel away from finitely many hyperplanes. -/
theorem avoid [Fintype E] {I : Type} {σ : Choice b E}
    (qs : I → Probe (Row b E)) (ok : ∀ i, ¬bad (qs i) σ)
    (s : Finset I) {P : Vec (Row b E) → Prop}
    (init : ∃ x, K σ x ∧ ∀ᶠ y in 𝓝 x, P y) :
    ∃ x, K σ x ∧ (∀ᶠ y in 𝓝 x, P y) ∧
      ∀ i ∈ s, (∃ z, qs i z ≠ 0) → qs i x ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨x, kx, px⟩ := init
    exact ⟨x,kx,px, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x, kx, px⟩ := init
    have step : ∃ w, K σ w ∧ ∀ᶠ y in 𝓝 w, P y ∧ ((∃ z, qs a z ≠ 0) → qs a y ≠ 0) := by
      by_cases nontr : ∃ z, qs a z ≠ 0
      · suffices ∃ w, K σ w ∧ (∀ᶠ y in 𝓝 w, P y) ∧ qs a w ≠ 0 by
          obtain ⟨w,kw,pw,nw⟩ := this
          exact ⟨w,kw,pw.and (((qs a).continuous_of_finiteDimensional.continuousAt.eventually_ne
            nw).mono fun _ hy _ => hy)⟩
        by_cases nz : qs a x = 0
        · have h : ¬∀ z, K σ z → qs a z = 0 := fun h => ok a ⟨nontr, h⟩
          push Not at h
          obtain ⟨z,kz,hz⟩ := h
          have kd : K σ (z-x) := by
            obtain ⟨a,ha⟩ := kx
            obtain ⟨c,hc⟩ := kz
            refine ⟨c-a,fun e => ?_⟩
            simp only [selected, Pi.sub_apply, Finset.sum_sub_distrib]
            exact congrArg₂ (· - ·) (hc e) (ha e)
          obtain ⟨t,ht,pt⟩ := small_step px.eventually_nhds (z-x)
          refine ⟨_,move kx kd t,pt,?_⟩
          have add (u v : Vec (Row b E)) : qs a (u + v) = (qs a).linear u + qs a v :=
            (qs a).map_vadd v u
          have h0 := add (z-x) x
          simp only [sub_add_cancel, nz, add_zero] at h0
          rw [add, map_smul, nz, add_zero, smul_eq_mul, ← h0]
          exact mul_ne_zero ht.ne' hz
        · exact ⟨_,kx,px,nz⟩
      · exact ⟨_,kx,px.and (by simp [nontr])⟩
    obtain ⟨w,kw,pw,hw⟩ := ih step
    refine ⟨w,kw,pw.mono (fun _ hy => hy.1),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact pw.self_of_nhds.2
    · exact hw _ hs

def sign (x : ℝ) : Ordering := if x < 0 then .lt else if 0 < x then .gt else .eq

theorem stable [Fintype E] {q : Probe E} {x : Vec E}
    (h : (∃ z, q z ≠ 0) → q x ≠ 0) : ∀ᶠ y in 𝓝 x, sign (q y) = sign (q x) := by
  by_cases hn : ∃ z, q z ≠ 0
  · rcases (h hn).lt_or_gt with lt|gt
    · exact ((q.continuous_of_finiteDimensional.tendsto x).eventually
        (eventually_lt_nhds lt)).mono fun _ hy => by simp [sign, lt, hy]
    · exact ((q.continuous_of_finiteDimensional.tendsto x).eventually
        (eventually_gt_nhds gt)).mono fun _ hy => by simp [sign, gt, hy, gt.not_gt, hy.not_gt]
  · push Not at hn
    simp [hn]

def shift (i : Fin b) (x : Vec (Row b E)) : Vec E →ᵃ[ℝ] Vec (Row b E) where
  toFun y p := (if p.2.1 = i then y p.1 else 0) + x p
  linear :=
    { toFun := fun y p => if p.2.1 = i then y p.1 else 0
      map_add' := by intro u v; funext p; by_cases h : p.2.1 = i <;> simp [h]
      map_smul' := by intro c v; funext p; by_cases h : p.2.1 = i <;> simp [h] }
  map_vadd' := by intro u v; funext p; by_cases h : p.2.1 = i <;> simp [h, add_assoc]

theorem shift_right (i : Fin b) (x : Vec (Row b E)) (y : Vec E) :
    compress (shift i x y) = y + compress x := by
  funext e
  simp only [compress, shift, AffineMap.coe_mk, min_add_add_left, Pi.add_apply, Finset.sum_add_distrib]
  simp

def strict (σ : Choice b E) (x : Vec (Row b E)) : Prop :=
  ∀ p : E × Fin b, x (p.1,p.2,σ p.1 p.2) < x (p.1,p.2,!(σ p.1 p.2))

theorem feasible [Fintype E] (σ : Choice b E) {P : Vec (Row b E) → Prop}
    (h : ∀ᶠ y in 𝓝 0, P y) : ∃ x, K σ x ∧ ∀ᶠ y in 𝓝 x, P y ∧ strict σ y := by
  let z : Vec (Row b E) := fun p => if p.2.2 = σ p.1 p.2.1 then 0 else 1
  obtain ⟨t,ht,pt⟩ := small_step h.eventually_nhds z
  refine ⟨_, ?_, pt.and (eventually_all.mpr ?_)⟩
  · refine ⟨0,fun e => ?_⟩
    simp [selected,z]
  · intro p
    have op : IsOpen {y : Vec (Row b E) | y (p.1,p.2,σ p.1 p.2) < y (p.1,p.2,!(σ p.1 p.2))} :=
      isOpen_lt (continuous_apply _) (continuous_apply _)
    apply op.eventually_mem
    cases hp : σ p.1 p.2 <;> simp [z,hp,ht]

theorem crush {σ : Choice b E} {x : Vec (Row b E)} (kx : K σ x) (sx : strict σ x) :
    ∃ c : ℝ, compress x = fun _ => c := by
  obtain ⟨c,hc⟩ := kx
  refine ⟨c,?_⟩
  funext e
  change (∑ i, min (x (e,i,false)) (x (e,i,true))) = c
  rw [← hc e]
  apply Finset.sum_congr rfl
  intro i _
  have lt := sx (e,i)
  cases eq : σ e i
  · simp [eq] at lt
    exact min_eq_left lt.le
  · simp [eq] at lt
    exact min_eq_right lt.le

/-- All the listed comparisons freeze on a single affine copy of the smaller problem. -/
theorem freeze [Fintype E] {I : Type} [Fintype I] (hb : 0 < b)
    {σ : Choice b E} (qs : I → Probe (Row b E)) (ok : ∀ i, ¬bad (qs i) σ)
    {P : Vec (Row b E) → Prop} (h : ∀ᶠ y in 𝓝 0, P y) :
    ∃ (L : Vec E →ᵃ[ℝ] Vec (Row b E)) (ans : I → Ordering) (c : ℝ),
      (∀ y, compress (L y) = fun e => y e + c) ∧
      ∀ᶠ y in 𝓝 0, P (L y) ∧ ∀ i, sign (qs i (L y)) = ans i := by
  obtain ⟨x,kx,px,hx⟩ := avoid qs ok Finset.univ (feasible σ h)
  let L := shift ⟨0,hb⟩ x
  have zero : L 0 = x := by funext p; simp [L,shift]
  obtain ⟨c,hc⟩ := crush kx px.self_of_nhds.2
  refine ⟨L,fun i => sign (qs i x),c,fun y => ?_,?_⟩
  · rw [shift_right, hc]; rfl
  · have c := L.continuous_of_finiteDimensional.tendsto 0
    rw [zero] at c
    exact c.eventually ((px.mono fun _ hy => hy.1).and
      (eventually_all.mpr fun i => stable (hx i (Finset.mem_univ _))))

#print axioms bad_unique
#print axioms active_pair
#print axioms freeze
end Batches
