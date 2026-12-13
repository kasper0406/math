import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite layer-cake inequality and its application to filtered linear maps. -/
namespace WeightedFiltration
open Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def tail (x f : I → ℝ) (t : ℝ) := ∑ i, if t ≤ x i then f i else 0

private theorem split (x f : I → ℝ) (s : Finset ℝ) (a m : ℝ)
    (hx : ∀ i, x i ∈ insert a s) (hm : ∀ b ∈ s, b ≤ m) (ha : m < a) :
    ∑ i, x i * f i =
    (∑ i, min m (x i) * f i) + (a - m) * tail x f a := by
  unfold tail
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases mem_insert.mp (hx i) with h|h
  · rw [h, min_eq_left ha.le, ite_eq_left le_rfl]
    ring
  · rw [min_eq_right (hm _ h), ite_eq_right (not_le_of_gt (lt_of_le_of_lt (hm _ h) ha))]
    ring

private theorem truncate (x f : I → ℝ) (m t : ℝ) :
    tail (fun i => min m (x i)) f t = if t ≤ m then tail x f t else 0 := by
  by_cases h : t ≤ m <;> simp [tail, h]

private theorem layers (s : Finset ℝ) (hs : 0 ∈ s)
    (x : I → ℝ) (y : J → ℝ) (f : I → ℝ) (g : J → ℝ)
    (hx : ∀ i, x i ∈ s) (hy : ∀ j, y j ∈ s)
    (h : ∀ t, tail y g t ≤ tail x f t)
    (hn : ∀ u ∈ s, 0 ≤ u) :
    ∑ j, y j * g j ≤ ∑ i, x i * f i := by
  induction s using Finset.induction_on_max generalizing x y with
  | empty => simp at hs
  | insert a s lt ih =>
    by_cases hz : 0 ∈ s
    · let m := s.max' ⟨0,hz⟩
      have hm : m ∈ s := max'_mem s _
      have bound : ∀ b ∈ s, b ≤ m := fun b hb => le_max' s b hb
      have hma := lt m hm
      have clip : ∀ b ∈ insert a s, min m b ∈ s := by
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · rwa [min_eq_left hma.le]
        · rwa [min_eq_right (bound _ hb)]
      rw [split y g s a m hy bound hma, split x f s a m hx bound hma]
      refine add_le_add (ih hz _ _ (fun i => clip _ (hx i)) (fun j => clip _ (hy j))
        ?_ (fun u hu => hn _ (mem_insert_of_mem hu))) (mul_le_mul_of_nonneg_left (h a)
        (sub_nonneg.mpr hma.le))
      intro t
      rw [truncate, truncate]
      split_ifs
      · exact h t
      · exact le_rfl
    · have ha : 0 = a := (mem_insert.mp hs).resolve_right hz
      have zero : ∀ b ∈ insert a s, b = 0 := by
        intro b hb
        rcases mem_insert.mp hb with hb'|hb'
        · exact hb'.trans ha.symm
        · exact le_antisymm ((lt b hb').le.trans ha.ge) (hn _ hb)
      simp [show x = fun _ => 0 from funext (fun i => zero _ (hx i)),
            show y = fun _ => 0 from funext (fun j => zero _ (hy j))]

theorem weighted (x : I → ℝ) (y : J → ℝ) (f : I → ℝ) (g : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ t, tail y g t ≤ tail x f t) :
    ∑ j, y j * g j ≤ ∑ i, x i * f i := by
  classical
  refine layers (insert 0 (univ.image x ∪ univ.image y)) (mem_insert_self ..)
    x y f g (fun i => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem x (mem_univ i))))
    (fun j => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem y (mem_univ j)))) h ?_
  intro u hu
  simp only [mem_insert, mem_union, mem_image, mem_univ, true_and] at hu
  rcases hu with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · exact le_rfl
  · exact hx i
  · exact hy j

/-- Filtered matrices keep their squared operator bound under diagonal
    reweighting. The output rows can include all outcomes of an instrument. -/
theorem filtered (A : J → I → ℂ) (C : ℝ)
    (bound : ∀ z : I → ℂ, ∑ j, ‖∑ i, A j i * z i‖ ^ 2 ≤ C * ∑ i, ‖z i‖ ^ 2)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (respect : ∀ j i, x i < y j → A j i = 0)
    (z : I → ℂ) :
    ∑ j, y j * ‖∑ i, A j i * z i‖ ^ 2 ≤ C * ∑ i, x i * ‖z i‖ ^ 2 := by
  let f (i : I) := C * ‖z i‖ ^ 2
  let g (j : J) := ‖∑ i, A j i * z i‖ ^ 2
  have ht : ∀ t, tail y g t ≤ tail x f t := by
    intro t
    let u (i : I) := if t ≤ x i then z i else 0
    have rhs : C * ∑ i, ‖u i‖ ^ 2 = tail x f t := by
      unfold tail
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold f u
      split_ifs <;> simp
    rw [← rhs]
    refine le_trans ?_ (bound u)
    apply sum_le_sum
    intro j _
    by_cases h : t ≤ y j
    · rw [ite_eq_left h]
      have eq : ∑ i, A j i * z i = ∑ i, A j i * u i := by
        apply sum_congr rfl
        intro i _
        by_cases hi : t ≤ x i
        · simp [u, hi]
        · simp [respect j i (lt_of_lt_of_le (lt_of_not_ge hi) h)]
      unfold g
      rw [eq]
    · rw [ite_eq_right h]
      exact sq_nonneg _
  refine (weighted x y f g hx hy ht).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

#print axioms weighted
#print axioms filtered
end
end WeightedFiltration
