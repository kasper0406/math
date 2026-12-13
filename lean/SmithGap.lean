import TreeSmith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic

/-! Strict log gaps and the endpoint split for a normalized Smith wedge. -/
namespace SmithGap
open Finset
noncomputable section

/-- Think of w as the list of log Smith numbers. Strict separation of the
selected entries suffices, even if the weights within each part are tied. -/
theorem strictTop {ι : Type*} (w : ι → ℝ) (s t : Finset ι)
    (hgap : ∀ i ∈ s, ∀ j ∉ s, w j < w i)
    (hcard : t.card = s.card) (hne : t ≠ s) :
    ∑ i ∈ t, w i < ∑ i ∈ s, w i := by
  classical
  have ha : (s \ t).Nonempty :=
    sdiff_nonempty.mpr (fun h => hne (eq_of_subset_of_card_le h hcard.le).symm)
  have hb : (t \ s).Nonempty :=
    sdiff_nonempty.mpr (fun h => hne (eq_of_subset_of_card_le h hcard.ge))
  obtain ⟨i,hi,hm⟩ := exists_min_image (s \ t) w ha
  have h₁ : ∑ j ∈ t \ s, w j < ∑ _j ∈ t \ s, w i :=
    sum_lt_sum_of_nonempty hb (fun j hj => hgap i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)
  have h₂ : ∑ _j ∈ s \ t, w i ≤ ∑ j ∈ s \ t, w j := sum_le_sum hm
  have hc : (t \ s).card = (s \ t).card := by
    have hu := card_sdiff_add_card_inter t s
    rw [inter_comm, hcard] at hu
    exact Nat.add_right_cancel (hu.trans (card_sdiff_add_card_inter s t).symm)
  rw [sum_const, hc, ← sum_const] at h₁
  have hd := add_lt_add_left (h₁.trans_le h₂) (∑ j ∈ s ∩ t, w j)
  have hu : ∑ j ∈ s \ t, w j + ∑ j ∈ s ∩ t, w j = ∑ j ∈ s, w j := by
    rw [← sum_union (by exact disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).2))]
    congr 1
    ext j
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hv : ∑ j ∈ t \ s, w j + ∑ j ∈ s ∩ t, w j = ∑ j ∈ t, w j := by
    rw [← sum_union (by exact disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).1))]
    congr 1
    ext j
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  linarith

/-- A drop after index k in a decreasing list indexed from zero. -/
theorem strictPrefix (w : ℕ → ℝ) (hw : Antitone w) (k : ℕ)
    (hdrop : w (k+1) < w k) (t : Finset ℕ) (ht : t.card = k+1)
    (hne : t ≠ range (k+1)) :
    ∑ j ∈ t, w j < ∑ j ∈ range (k+1), w j := by
  apply strictTop w _ _ _ (by simpa) hne
  intro i hi j hj
  have hu := Nat.le_of_lt_succ (mem_range.mp hi)
  have hv : k+1 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
  exact (hw hv).trans_lt (hdrop.trans_le (hw hu))

/-- Positive singular-number form, before taking logs. -/
theorem strictTopProduct {ι : Type*} (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (s t : Finset ι) (hgap : ∀ i ∈ s, ∀ j ∉ s, σ j < σ i)
    (hcard : t.card = s.card) (hne : t ≠ s) :
    ∏ j ∈ t, σ j < ∏ j ∈ s, σ j := by
  have hp (a : Finset ι) : 0 < ∏ j ∈ a, σ j := prod_pos (fun i _ => hσ i)
  rw [← Real.log_lt_log_iff (hp t) (hp s),
    Real.log_prod t σ (fun i _ => (hσ i).ne'), Real.log_prod s σ (fun i _ => (hσ i).ne')]
  exact strictTop (fun i => Real.log (σ i)) s t (fun i hi j hj =>
    Real.log_lt_log (hσ j) (hgap i hi j hj)) hcard hne

variable {I J U K : Type*} [Field K] [Fintype U] [DecidableEq U]

/-- Row and column changes of a diagonal with one active coordinate. -/
theorem oneEntry (A : Matrix I U K) (B : Matrix U J K) (d : U → K) (p : U)
    (h : ∀ q, q ≠ p → d q = 0) (i : I) (j : J) :
    (A * Matrix.diagonal d * B) i j = (A i p * d p) * B p j := by
  rw [Matrix.mul_apply, sum_eq_single p]
  · rw [Matrix.mul_diagonal]
  · intro q _ hq
    rw [Matrix.mul_diagonal, h q hq, mul_zero, zero_mul]
  · intro hp
    exact False.elim (hp (mem_univ _))

omit [Fintype U] [DecidableEq U] in
/-- Index the diagonal by distinct equal-sized subsets. The reduction
hypothesis says exactly the maximizing log weights survive. -/
theorem reducedSupport {ι : Type*} (w : ι → ℝ) (f : U → Finset ι)
    (hf : Function.Injective f) (p : U) (d : U → K)
    (hc : ∀ q, (f q).card = (f p).card)
    (hg : ∀ i ∈ f p, ∀ j ∉ f p, w j < w i)
    (hred : ∀ q, d q ≠ 0 ↔ (∑ j ∈ f q, w j) = ∑ j ∈ f p, w j) :
    d p ≠ 0 ∧ ∀ q, q ≠ p → d q = 0 := by
  refine ⟨(hred p).mpr rfl, ?_⟩
  intro q hq
  by_contra hn
  exact (strictTop w (f p) (f q) hg (hc q) (fun h => hq (hf h))).ne ((hred q).mp hn)

/-- End-to-end split for all row and column transformations, given the
two attained one-sided maxima and the normalized reduction rule. -/
theorem splitWedge {ι : Type*} (w : ι → ℝ) (f : U → Finset ι)
    (hf : Function.Injective f) (p : U) (d : U → K)
    (hc : ∀ q, (f q).card = (f p).card)
    (hg : ∀ i ∈ f p, ∀ j ∉ f p, w j < w i)
    (hred : ∀ q, d q ≠ 0 ↔ (∑ j ∈ f q, w j) = ∑ j ∈ f p, w j)
    (A : Matrix I U K) (B : Matrix U J K)
    (a : I → ℝ) (b : J → ℝ) (x y : ℝ)
    (hx : IsGreatest {r | ∃ i, A i p ≠ 0 ∧ a i = r} x)
    (hy : IsGreatest {r | ∃ j, B p j ≠ 0 ∧ b j = r} y) :
    IsGreatest {r | ∃ i j, (A * Matrix.diagonal d * B) i j ≠ 0 ∧ a i + b j = r}
      (x+y) := by
  obtain ⟨hp,hd⟩ := reducedSupport w f hf p d hc hg hred
  simp only [oneEntry A B d p hd]
  apply TreeSmith.rankOneMax (fun i => A i p * d p) (fun j => B p j) a b x y _ hy
  have hn (i : I) : (A i p * d p ≠ 0) ↔ A i p ≠ 0 :=
    ⟨left_ne_zero_of_mul, fun h => mul_ne_zero h hp⟩
  simpa only [hn] using hx

#print axioms strictTopProduct
#print axioms strictPrefix
#print axioms oneEntry
#print axioms splitWedge
end
end SmithGap
