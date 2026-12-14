import GrowthJointExchange

/-! A strict cut of the residual of a nearest capped base is saturated.
Only submodularity is used, not monotonicity of the set function. -/
namespace GrowthJoint
open Finset
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable (r : Finset τ → ℝ) (c x y : τ → ℝ)
  (hr : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
  (hx : x ∈ base r c) (hm : ∀ z ∈ base r c, gap x y ≤ gap z y)

include hr hx in
theorem tight (a b : Finset τ) (ha : ∑ i ∈ a, x i = r a) (hb : ∑ i ∈ b, x i = r b) :
    (∑ i ∈ a ∪ b, x i = r (a ∪ b)) ∧ (∑ i ∈ a ∩ b, x i = r (a ∩ b)) := by
  have he : (∑ i ∈ a ∪ b, x i)+(∑ i ∈ a ∩ b, x i) =
      (∑ i ∈ a, x i)+(∑ i ∈ b, x i) := sum_union_inter
  constructor <;> linarith only [hr a b,ha,hb,he,hx.2.1 (a ∪ b),hx.2.1 (a ∩ b)]

variable (S : Finset τ) (hS : ∀ i ∉ S, ∀ j ∈ S, x j - y j < x i - y i)
include hr hx hm hS

theorem exclude (j : τ) (hj : j ∈ S) (hcap : x j < c j) (I : Finset τ) :
    ∃ T : Finset τ, j ∈ T ∧ (∑ i ∈ T, x i = r T) ∧
      ∀ i ∈ I, i ∉ S → i ∈ T → x i = 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨univ,mem_univ _,hx.2.2,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨T,ht,he,hu⟩ := ih
    by_cases h : i ∉ S ∧ 0 < x i
    · obtain ⟨U,hj',hi',he'⟩ := exchange r c x y hx hm i j h.2 hcap (hS i h.1 j hj)
      refine ⟨T ∩ U,mem_inter.mpr ⟨ht,hj'⟩,(tight r c x hr hx T U he he').2,?_⟩
      intro k hk hk' hk''
      rcases mem_insert.mp hk with rfl | hk
      · exact (hi' (mem_inter.mp hk'').2).elim
      exact hu k hk hk' (mem_inter.mp hk'').1
    refine ⟨T,ht,he,?_⟩
    intro k hk hk' hk''
    rcases mem_insert.mp hk with rfl | hk
    · exact le_antisymm (le_of_not_gt fun hpos => h ⟨hk',hpos⟩) (hx.1 _).1
    exact hu k hk hk' hk''

theorem saturate (hr0 : r ∅ = 0) (I : Finset τ) :
    ∃ T : Finset τ, (∑ i ∈ T, x i = r T) ∧
      (∀ i ∈ T, i ∉ S → x i = 0) ∧ (∀ j ∈ I, j ∈ S → j ∉ T → x j = c j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp [hr0],by simp,by simp⟩
  | @insert j I _ ih =>
    obtain ⟨T,ht,hu,hv⟩ := ih
    by_cases h : j ∈ S ∧ x j < c j
    · obtain ⟨U,hj,he,hw⟩ := exclude r c x y hr hx hm S hS j h.1 h.2 univ
      refine ⟨T ∪ U,(tight r c x hr hx T U ht he).1,?_,?_⟩
      · intro i hi h'
        rcases mem_union.mp hi with hi | hi
        · exact hu i hi h'
        exact hw i (mem_univ _) h' hi
      intro k hk hk' hk''
      rcases mem_insert.mp hk with rfl | hk
      · exact (hk'' (mem_union_right _ hj)).elim
      exact hv k hk hk' (fun h => hk'' (mem_union_left _ h))
    refine ⟨T,ht,hu,?_⟩
    intro k hk hk' hk''
    rcases mem_insert.mp hk with rfl | hk
    · exact le_antisymm (hx.1 _).2 (le_of_not_gt fun hlt => h ⟨hk',hlt⟩)
    exact hv k hk hk' hk''

theorem cut (hr0 : r ∅ = 0) :
    ∃ T : Finset τ, r T + ∑ i ∈ S \ T, c i = ∑ i ∈ S, x i := by
  obtain ⟨T,ht,hu,hv⟩ := saturate r c x y hr hx hm S hS hr0 univ
  have he : ∑ i ∈ S ∩ T, x i = ∑ i ∈ T, x i := by
    refine sum_subset inter_subset_right fun i hi hi' => hu i hi ?_
    exact fun h => hi' (mem_inter.mpr ⟨h,hi⟩)
  have hc : ∑ i ∈ S \ T, c i = ∑ i ∈ S \ T, x i :=
    sum_congr rfl fun i hi => (hv i (mem_univ i) (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).symm
  have hs : S \ (S ∩ T) = S \ T := by ext; simp
  refine ⟨T,?_⟩
  rw [← ht,← he,hc,add_comm,← hs]
  exact sum_sdiff inter_subset_left

#print axioms cut
end
end GrowthJoint
