import GrowthJointCut

/-! Common capped fractional bases from a two-sided cover inequality. -/
namespace GrowthJoint
open Finset
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem envelope (r s : Finset τ → ℝ) (c x y : τ → ℝ)
    (hr0 : r ∅ = 0) (hs0 : s ∅ = 0) (hc : ∀ t, 0 ≤ c t)
    (hr : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hs : ∀ a b, s (a ∪ b) + s (a ∩ b) ≤ s a + s b)
    (hx : x ∈ base r c) (hy : y ∈ base s c)
    (hmx : ∀ z ∈ base r c, gap x y ≤ gap z y)
    (hmy : ∀ z ∈ base s c, gap y x ≤ gap z x) :
    ∃ a b, r a + s b + (∑ i ∈ (a ∪ b)ᶜ, c i) ≤ ∑ t, min (x t) (y t) := by
  let S := univ.filter (fun i => x i ≤ y i)
  have hS (i : τ) : i ∈ S ↔ x i ≤ y i := by simp [S]
  have hx' (i) (hi : i ∉ S) (j) (hj : j ∈ S) : x j - y j < x i - y i :=
    lt_of_le_of_lt (sub_nonpos.mpr ((hS j).mp hj))
      (sub_pos.mpr (lt_of_not_ge (fun h => hi ((hS i).mpr h))))
  have hy' (i) (hi : i ∉ Sᶜ) (j) (hj : j ∈ Sᶜ) : y j - x j < y i - x i := by
    have hu := hx' j (mem_compl.mp hj) i (not_not.mp (fun h => hi (mem_compl.mpr h)))
    linarith only [hu]
  obtain ⟨a,ha⟩ := cut r c x y hr hx hmx S hx' hr0
  obtain ⟨b,hb⟩ := cut s c y x hs hy hmy Sᶜ hy' hs0
  have ht : ∑ i ∈ (a ∪ b)ᶜ, c i ≤ (∑ i ∈ S \ a, c i) + ∑ i ∈ Sᶜ \ b, c i := by
    have hd : Disjoint (S \ a) (Sᶜ \ b) := disjoint_left.mpr fun i hi hi' =>
      mem_compl.mp (mem_sdiff.mp hi').1 (mem_sdiff.mp hi).1
    rw [← sum_union hd]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hc i)
    intro i hi
    simp only [mem_compl,mem_union,mem_sdiff] at hi ⊢
    tauto
  have h1 : (∑ t ∈ S, min (x t) (y t)) = ∑ t ∈ S, x t :=
    sum_congr rfl fun t ht => min_eq_left ((hS t).mp ht)
  have h2 : (∑ t ∈ Sᶜ, min (x t) (y t)) = ∑ t ∈ Sᶜ, y t :=
    sum_congr rfl fun t ht => min_eq_right (le_of_not_ge fun h => mem_compl.mp ht ((hS t).mpr h))
  refine ⟨a,b,?_⟩
  rw [← sum_add_sum_compl S,h1,h2]
  linarith only [ha,hb,ht]

theorem packing (r s : Finset τ → ℝ) (c : τ → ℝ)
    (hr0 : r ∅ = 0) (hs0 : s ∅ = 0) (hrn : ∀ a, 0 ≤ r a) (hsn : ∀ a, 0 ≤ s a)
    (hc : ∀ t, 0 ≤ c t)
    (hr : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hs : ∀ a b, s (a ∪ b) + s (a ∩ b) ≤ s a + s b)
    (he : r univ = s univ)
    (h : ∀ a b, r univ ≤ r a + s b + ∑ i ∈ (a ∪ b)ᶜ, c i) :
    ∃ x : τ → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ c t) ∧
      (∀ a, ∑ i ∈ a, x i ≤ r a) ∧ (∀ a, ∑ i ∈ a, x i ≤ s a) ∧ (∑ t, x t) = r univ := by
  have h1 : (base r c).Nonempty :=
    GrowthFraction.packing r c hr0 hrn hc hr (fun a => by simpa [hs0] using h a ∅)
  have h2 : (base s c).Nonempty :=
    GrowthFraction.packing s c hs0 hsn hc hs (fun b => by simpa [hr0,he] using h ∅ b)
  obtain ⟨x,hx,y,hy,hx',hy'⟩ := closest r s c h1 h2
  obtain ⟨a,b,hab⟩ := envelope r s c x y hr0 hs0 hc hr hs hx hy hx' hy'
  have hu (a : Finset τ) : ∑ i ∈ a, min (x i) (y i) ≤ r a :=
    (sum_le_sum fun _ _ => min_le_left _ _).trans (hx.2.1 a)
  have hv (a : Finset τ) : ∑ i ∈ a, min (x i) (y i) ≤ s a :=
    (sum_le_sum fun _ _ => min_le_right _ _).trans (hy.2.1 a)
  exact ⟨fun i => min (x i) (y i),fun i => ⟨le_min (hx.1 i).1 (hy.1 i).1,
    (min_le_left _ _).trans (hx.1 i).2⟩,hu,hv,le_antisymm (hu _) ((h a b).trans hab)⟩

#print axioms envelope
#print axioms packing
end
end GrowthJoint
