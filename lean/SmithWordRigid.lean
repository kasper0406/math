import SmithWordCount
import Mathlib.Logic.Equiv.Fintype

/-! A collision criterion for simultaneous block permutations. A word
that is sorted down each column, with each column an initial segment of the
alphabet, is rigid under permutations which preserve batch minus row rank
and cause no column repetition. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset
noncomputable section

variable {D A C : Type} [Fintype A]

theorem initial_sum (x y : A → D) (f : D → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hi : ∀ a i, f i < f (x a) → ∃ b, x b = i) :
    ∑ a, f (x a) ≤ ∑ a, f (y a) := by
  classical
  let s := univ.image x
  let t := univ.image y
  have hc : s.card = t.card := (card_image_of_injective _ hx).trans
    (card_image_of_injective _ hy).symm
  let e : ↥(s \ t) ≃ ↥(t \ s) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe,card_sdiff_eq_card_sdiff_iff,hc])
  have hv : ∑ i ∈ s \ t, f i ≤ ∑ i ∈ t \ s, f i := by
    rw [← sum_attach,← sum_attach (t \ s)]
    change ∑ i : ↥(s \ t), f i.val ≤ ∑ i : ↥(t \ s), f i.val
    rw [← Equiv.sum_comp e (fun i => f i.val)]
    refine sum_le_sum fun i _ => le_of_not_gt fun hlt => ?_
    obtain ⟨a,_,ha⟩ := mem_image.mp (mem_sdiff.mp i.property).1
    obtain ⟨b,hb⟩ := hi a (e i).val (ha ▸ hlt)
    exact (mem_sdiff.mp (e i).property).2 (mem_image.mpr ⟨b,mem_univ _,hb⟩)
  have he : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
    exact sum_sdiff_le_sum_sdiff.mp hv
  simpa only [s,t,sum_image hx.injOn,sum_image hy.injOn] using he

variable [Fintype C] [DecidableEq C]

def Initial (x : A → D) (f : D → ℝ) (col : A → C) :=
  (∀ a b, col a = col b → x a = x b → a = b) ∧
  ∀ a i, f i < f (x a) → ∃ b, col b = col a ∧ x b = i

theorem Initial.weighted {x : A → D} {f : D → ℝ} {col : A → C}
    (h : Initial x f col) (y : A → D)
    (hy : ∀ a b, col a = col b → y a = y b → a = b)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) :
    (∑ a, w (col a) * f (x a)) ≤ ∑ a, w (col a) * f (y a) := by
  rw [← Fintype.sum_fiberwise col,← Fintype.sum_fiberwise col (fun a => w (col a) * f (y a))]
  refine sum_le_sum fun c _ => ?_
  have he (a : {a // col a = c}) : col a.val = c := a.property
  simp only [he,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw c)
  exact initial_sum (fun a : {a // col a = c} => x a.val) (fun a => y a.val) f
    (fun a b he => Subtype.ext (h.1 _ _ (a.property.trans b.property.symm) he))
    (fun a b he => Subtype.ext (hy _ _ (a.property.trans b.property.symm) he))
    (fun a i hi => by
      obtain ⟨b,hb,he⟩ := h.2 a.val i hi
      exact ⟨⟨b,hb.trans a.property⟩,he⟩)

theorem Initial.rigid {x : A → D} {f : D → ℝ} {col : A → C}
    (h : Initial x f col) (hf : Function.Injective f)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (τ : Equiv.Perm A)
    (ht : ∀ a, w (col (τ a)) - f (x (τ a)) = w (col a) - f (x a))
    (hy : ∀ a b, col a = col b → x (τ a) = x (τ b) → a = b) :
    ∀ a, x (τ a) = x a := by
  have hs := h.weighted (fun a => x (τ a)) hy w hw
  have he (a : A) :
      (f (x (τ a)) - f (x a))^2 + 2 * (w (col a) * f (x (τ a))) =
      (2 * (w (col (τ a)) * f (x (τ a))) - (f (x (τ a)))^2) + (f (x a))^2 := by
    linear_combination -2 * f (x (τ a)) * ht a
  have h0 : ∑ a, (f (x (τ a)) - f (x a))^2 ≤ 0 := by
    have hh := sum_congr (s₁ := univ) rfl (fun a _ => he a)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,
      Equiv.sum_comp τ (fun a => w (col a) * f (x a)),
      Equiv.sum_comp τ (fun a => (f (x a))^2)] at hh
    linarith
  intro a
  have ha := (single_le_sum (f := fun b => (f (x (τ b)) - f (x b))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans h0
  exact hf (by nlinarith)

#print axioms Initial.rigid
end
end SmithMixed.Flag.Joint.BlockWord
