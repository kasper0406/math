import GrowthJointTensor

/-! A sufficient certificate for three simultaneous rank constraints.
The three set functions need not satisfy a matroid intersection theorem. -/
namespace GrowthJoint.Three
open Finset
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

local notation "F" => τ → ℝ
local notation "R" => Finset τ → ℝ


structure Rank (r : R) : Prop where
  empty : r ∅ = 0
  mono : ∀ a b, a ⊆ b → r a ≤ r b
  submod : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b

def bases (r : R) := base r (fun _ => r univ + 1)

def Ready (r : R) (x w : F) : Prop :=
  x ∈ bases r ∧ ∀ t : ℝ, (∑ i ∈ univ.filter (fun i => t < w i), x i) =
    r (univ.filter (fun i => t < w i))

theorem nonempty (r : R) (hr : Rank r) : (bases r).Nonempty := by
  have hn (a) : 0 ≤ r a := hr.empty ▸ hr.mono ∅ a (empty_subset a)
  refine GrowthFraction.packing r _ hr.empty hn (fun i => by linarith only [hn univ])
    hr.submod ?_
  intro s
  by_cases h : s = univ
  · simp [h]
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h'
    exact h (eq_univ_of_forall h')
  apply le_add_of_nonneg_of_le (hn s)
  have he : r univ + 1 ≤ ∑ _i ∈ sᶜ, (r univ + 1) :=
    single_le_sum (f:=fun _ => r univ + 1) (fun _ _ => by linarith only [hn univ])
      (mem_compl.mpr hi)
  linarith only [he]

theorem ready (r : R) (hr : Rank r) (x q : F) (hx : x ∈ bases r)
    (hm : ∀ z ∈ bases r, gap x q ≤ gap z q) : Ready r x (q-x) := by
  refine ⟨hx,?_⟩
  intro t
  let S := univ.filter (fun i => t < (q-x) i)
  have hS (i) (hi : i ∉ S) (j) (hj : j ∈ S) : x j - q j < x i - q i := by
    have hu : q i - x i ≤ t := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hv : t < q j - x j := (mem_filter.mp hj).2
    linarith only [hu,hv]
  obtain ⟨T,ht,hu,hv⟩ := saturate r _ x q hr.submod hx hm S hS hr.empty univ
  have he : S ⊆ T := by
    intro i hi
    by_contra h
    have hi' := hv i (mem_univ _) hi h
    have hn : x i ≤ ∑ j, x j := single_le_sum (f:=x) (fun j _ => (hx.1 j).1) (mem_univ i)
    linarith only [hn,hx.2.2,hi']
  have he' : (∑ i ∈ S, x i) = ∑ i ∈ T, x i :=
    sum_subset he fun i hi hi' => hu i hi hi'
  exact le_antisymm (hx.2.1 S) ((hr.mono _ _ he).trans_eq (he'.trans ht).symm)

def mean (x y z c : F) (i : τ) := min (c i) ((x i+y i+z i)/3)

omit [DecidableEq τ] in
theorem mean_best (x y z q c : F) (hq : q ≤ c) :
    gap x (mean x y z c)+gap y (mean x y z c)+gap z (mean x y z c) ≤
      gap x q+gap y q+gap z q := by
  unfold gap
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold mean
  rcases le_total (c i) ((x i + y i + z i)/3) with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hq i)) (sub_nonneg.mpr h),sq_nonneg (c i-q i)]
  rw [min_eq_right h]
  linarith only [sq_nonneg (x i + y i + z i - 3*q i)]

omit [DecidableEq τ] [Fintype τ] in
theorem mean_mem (x y z c : F) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (hc : ∀ i, 0 ≤ c i) : mean x y z c ∈ Set.Icc (0 : F) c :=
  ⟨fun i => le_min (hc i) (by have := hx i; have := hy i; have := hz i; positivity),
    fun _ => min_le_left _ _⟩

theorem triple (r s t : R) (c : F) (hr : Rank r) (hs : Rank s) (ht : Rank t)
    (hc : ∀ i, 0 ≤ c i) :
    ∃ x y z : F, Ready r x (mean x y z c - x) ∧ Ready s y (mean x y z c - y) ∧
      Ready t z (mean x y z c - z) := by
  let S := (bases r) ×ˢ ((bases s) ×ˢ ((bases t) ×ˢ Set.Icc (0 : F) c))
  have hk : IsCompact S := (compact _ _).prod
    ((compact _ _).prod ((compact _ _).prod isCompact_Icc))
  have hn : S.Nonempty := (nonempty _ hr).prod
    ((nonempty _ hs).prod ((nonempty _ ht).prod ⟨0,le_rfl,hc⟩))
  let cost := fun p : (τ → ℝ) × (τ → ℝ) × (τ → ℝ) × (τ → ℝ) =>
    gap p.1 p.2.2.2 + gap p.2.1 p.2.2.2 + gap p.2.2.1 p.2.2.2
  have hf : Continuous cost := by unfold cost gap; fun_prop
  obtain ⟨⟨x,y,z,q⟩,⟨hx,hy,hz,hq⟩,hm⟩ := hk.exists_isMinOn hn hf.continuousOn
  have hu := mean_mem x y z c (fun i => (hx.1 i).1) (fun i => (hy.1 i).1)
    (fun i => (hz.1 i).1) hc
  have hv := mean_best x y z q c hq.2
  refine ⟨x,y,z,ready r hr _ _ hx ?_,ready s hs _ _ hy ?_,ready t ht _ _ hz ?_⟩
  · intro u h
    have he := hv.trans (hm (show (u,y,z,mean x y z c) ∈ S from ⟨h,hy,hz,hu⟩))
    exact le_of_add_le_add_right (le_of_add_le_add_right he)
  · intro u h
    have he := hv.trans (hm (show (x,u,z,mean x y z c) ∈ S from ⟨hx,h,hz,hu⟩))
    exact le_of_add_le_add_left (le_of_add_le_add_right he)
  · intro u h
    have he := hv.trans (hm (show (x,y,u,mean x y z c) ∈ S from ⟨hx,hy,h,hu⟩))
    exact le_of_add_le_add_left he

#print axioms triple
end
end GrowthJoint.Three
