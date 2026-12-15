import PredictSlot
import Mathlib.Data.Fintype.Card

namespace CycleSSSP.Prediction
noncomputable section
variable {V S : Type} {E : Graph V} {P : Labels V} {r k : ℕ}

/-- A forecast can depend both on a vertex and on the chosen alternative. -/
def Fits (h : V → Fin r → ℝ) (b : V → ℝ) (x : V) (z : ℝ) (e : ℝ) :=
  ∃ a, e-b x ≤ z-h x a ∧ z-h x a ≤ e+b x

/-- Each failed pass is represented by its actual first gap. Later covers
include the neighborhood of every previous observation, for all choices
at both endpoints. No prediction of the hidden choices is assumed. -/
structure History (E : Graph V) (P : Labels V) (h : V → Fin r → ℝ) (b : V → ℝ)
    (q : ℕ) (x : Fin q → V) (z : Fin q → ℝ) (C D : Fin q → Labels V) : Prop where
  valid : ∀ i, Checked E P (D i) (C i)
  selected : ∀ i, First E P (D i) (x i) (z i)
  expanded : ∀ i j, i < j → ∀ a y t, Fits h b y t (z i-h (x i) a) → C j y t

structure Groups (E : Graph V) (P : Labels V) (h : V → Fin r → ℝ)
    (b : V → ℝ) (a : V → Fin r) (g : V → Fin k) : Prop where
  close : ∀ x y s t, Least (Walk E P) x s → Least (Walk E P) y t → g x = g y →
    s-h x (a x)-b y ≤ t-h y (a y) ∧ t-h y (a y) ≤ s-h x (a x)+b y

variable {q : ℕ} {h : V → Fin r → ℝ} {b : V → ℝ} {a : V → Fin r}
    {g : V → Fin k} {x : Fin q → V} {z : Fin q → ℝ} {C D : Fin q → Labels V}

theorem distinct (nn : Nonneg E) (seq : History E P h b q x z C D)
    (classes : Groups E P h b a g) {i j : Fin q} (lt : i < j) : g (x i) ≠ g (x j) := by
  intro same
  obtain ⟨p,_⟩ := first_exact nn (seq.valid i) (seq.selected i)
  obtain ⟨w,miss⟩ := first_exact nn (seq.valid j) (seq.selected j)
  exact miss (seq.expanded i j lt (a (x i)) _ _
    ⟨a (x j),classes.close _ _ _ _ p w same⟩)

theorem miss_bound (nn : Nonneg E) (seq : History E P h b q x z C D)
    (classes : Groups E P h b a g) : q ≤ k := by
  have inj : Function.Injective (fun i => g (x i)) := by
    intro i j eq
    rcases lt_trichotomy i j with l|m|l
    · exact (distinct nn seq classes l eq).elim
    · exact m
    · exact (distinct nn seq classes l eq.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem three_cells {c e t w : ℝ} (pos : 0 < w)
    (lo : e-w ≤ t-c) (hi : t-c ≤ e+w) :
    (c+e-w ≤ t ∧ t < c+e) ∨ (c+e ≤ t ∧ t < c+e+w) ∨
    (c+e+w ≤ t ∧ t < c+e+w+w) := by
  rcases lt_or_ge t (c+e) with p|p
  · exact Or.inl ⟨by linarith,p⟩
  rcases lt_or_ge t (c+e+w) with l|l
  · exact Or.inr (Or.inl ⟨p,l⟩)
  · exact Or.inr (Or.inr ⟨l,by linarith⟩)

theorem singleton {c e t : ℝ} (lo : e-0 ≤ t-c) (hi : t-c ≤ e+0) : t = c+e := by
  linarith

#print axioms distinct
#print axioms miss_bound
#print axioms three_cells
#print axioms singleton
end
end CycleSSSP.Prediction
