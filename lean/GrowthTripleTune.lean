import GrowthTripleYoung

/-! A free product multiplier c>1 for the quadratic residual bound. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem phase_scale {J : Type} [Fintype J] {f : J × J × J → ℂ} {b c : ℝ}
    (hc : 0 ≤ c) (hf : PhaseBound f b) :
    PhaseBound (fun p => (c:ℂ)*f p) (c*b) := by
  intro x y z hx hy hz
  simp only [mul_assoc,← mul_sum,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [mul_assoc] using hf x y z hx hy hz

def rate (c : ℝ) : ℝ := c^2/(4*(c-1))

theorem rate_nonneg {c : ℝ} (hc : 1 < c) : 0 ≤ rate c :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le))

theorem young {c : ℝ} (hc : 1 < c) (x y : ℝ) :
    c * (x*y) ≤ (c-1)*x^2 + rate c * y^2 := by
  rw [← sub_le_iff_le_add',rate,div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hc))).mpr
  nlinarith only [sq_nonneg (2*(c-1)*x-c*y)]

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

omit [DecidableEq ι] in
theorem tunePoint {c : ℝ} (hc : 1 < c) (hn : 0 < n) (p : D) :
    mass X Y Z p ≤ ((rate c:ℂ)*energyTerm A B C X Y Z p +
      ∑ t, (c:ℂ)*atom A B C X Y Z t p).re := by
  have h := congrArg Complex.re (identity A B C X Y Z p)
  simp only [Complex.add_re,Complex.ofReal_re] at h
  rw [← mul_sum]
  simp only [energyTerm,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h' : c * (extra A B C X Y Z p).re ≤
      (c-1)*mass X Y Z p + rate c * (‖discrepancy A B C X Y Z p‖^2 / n) := by
    apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (zero_le_one.trans hc.le)).trans
    simp only [extra,mass,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hn.le,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (young hc _ _) hn.le
  linarith only [congrArg (fun z => c*z) h,h']

def scaled (c : ℝ) : Option τ → D → ℂ
  | none => fun p => (rate c:ℂ)*energyTerm A B C X Y Z p
  | some t => fun p => (c:ℂ)*atom A B C X Y Z t p

def price (c ε : ℝ) : Option τ → ℝ
  | none => rate c * (n^2 * ε^2)
  | some t => c*(g t/n)

theorem tuned_common [DecidableEq τ] {c ε : ℝ} (hc : 1 < c) (hn : 0 < n)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    Compatible (aug (flat A)) (aug (flat B)) (aug (flat C)) (price A B C c ε) := by
  have h0 := zero_le_one.trans hc.le
  have hr := rate_nonneg hc
  apply resolve _ _ _ _ (aug_rank _) (aug_rank _) (aug_rank _)
  · intro t
    cases t <;> simp only [price,growth] <;> positivity
  intro x y z a b d hx hy hz
  obtain ⟨P,α,hP,ht,hα',hα⟩ := aug_adapted (flat A) x a hx
  obtain ⟨Q,β,hQ,hu,hβ',hβ⟩ := aug_adapted (flat B) y b hy
  obtain ⟨R,γ,hR,hv,hγ',hγ⟩ := aug_adapted (flat C) z d hz
  have hdom (p) : mass P Q R p ≤ (∑ i, scaled A B C P Q R c i p).re := by
    rw [Fintype.sum_option]
    exact tunePoint A B C P Q R hc hn p
  have hph (i) : PhaseBound (scaled A B C P Q R c i) (price A B C c ε i) := by
    cases i with
    | none => exact phase_scale hr (energyBound A B C P Q R hP hQ hR hn he)
    | some t => exact phase_scale h0 (phase A B C P Q R hP hQ hR t)
  have hs (i p) (h : scaled A B C P Q R c i p ≠ 0) :
      a i ≤ α p.1 ∧ b i ≤ β p.2.1 ∧ d i ≤ γ p.2.2 := by
    cases i with
    | none => exact ⟨hα' _,hβ' _,hγ' _⟩
    | some t =>
      have hh : atom A B C P Q R t p ≠ 0 := fun h' => h (by simp [scaled,h'])
      obtain ⟨h₁,h₂,h₃⟩ := support A B C P Q R t p hh
      exact ⟨hα _ _ h₁,hβ _ _ h₂,hγ _ _ h₃⟩
  have h := dominate _ _ _ hdom (fun p => by unfold mass; positivity) hph
    (marginals P Q R hP hQ hR hn) α β γ a b d hs
  rw [ht,hu,hv] at h
  simp only [sum_add_distrib]
  exact h

#print axioms tuned_common
end
end GrowthTriple
