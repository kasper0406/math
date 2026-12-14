import GrowthTripleRobust

/-! Quadratic residual charge through pointwise domination. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem dominate {J L : Type} [Fintype L] [Fintype J]
    (μ : J × J × J → ℝ) (f : L → J × J × J → ℂ) (c : L → ℝ)
    (hex : ∀ p, μ p ≤ (∑ i, f i p).re) (hn : ∀ p, 0 ≤ μ p)
    (hf : ∀ i, PhaseBound (f i) (c i)) (hm : Balanced μ 1)
    (a b d : J → ℝ) (α β γ : L → ℝ)
    (hs : ∀ i p, f i p ≠ 0 → α i ≤ a p.1 ∧ β i ≤ b p.2.1 ∧ γ i ≤ d p.2.2) :
    0 ≤ ((∑ i, a i)+(∑ i, b i)+(∑ i, d i)) +
      ∑ i, max (0 - (α i + β i + γ i)) 0 * c i := by
  let w := fun p => max (0 - charge a b d p) 0
  have hh : ∑ p, μ p * (0 - charge a b d p) ≤
      ∑ i, max (0 - (α i + β i + γ i)) 0 * c i := by
    calc
      _ ≤ ∑ p, (∑ i, f i p).re * w p :=
        sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (le_max_left _ _) (hn p)).trans
          (mul_le_mul_of_nonneg_right (hex p) (le_max_right _ _))
      _ = Complex.re (∑ i, ∑ p, f i p * (w p:ℂ)) := by
        rw [sum_comm]
        simp only [← sum_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      _ ≤ _ := (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
        (sum_le_sum fun i _ => GrowthJoint.Fejer.atom _ (hf i) a b d (α i) (β i) (γ i) 0 (hs i)))
  rw [GrowthJoint.Fejer.marginals μ hm,mul_zero,one_mul] at hh
  linarith only [hh]

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def energyTerm (p : D) : ℂ := ((‖discrepancy A B C X Y Z p‖^2 / n : ℝ) : ℂ)

theorem energyBound (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) (hn : 0 < n)
    {ε : ℝ} (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    PhaseBound (energyTerm A B C X Y Z) (n^2 * ε^2) := by
  intro x y z hx hy hz
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,hx,hy,hz,mul_one,energyTerm,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n),norm_div,norm_pow,norm_norm,← sum_div,
    invariant _ _ _ _ _ _ hX hY hZ]
  exact (div_le_iff₀ hn).mpr (he.trans_eq (by ring))

omit [DecidableEq ι] in
theorem dominatePoint (hn : 0 < n) (p : D) :
    mass X Y Z p ≤ (energyTerm A B C X Y Z p +
      ∑ t, (2:ℂ)*atom A B C X Y Z t p).re := by
  have h := congrArg Complex.re (identity A B C X Y Z p)
  simp only [Complex.add_re,Complex.ofReal_re] at h
  rw [← mul_sum,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,energyTerm,Complex.ofReal_re]
  have h' : 2 * (extra A B C X Y Z p).re ≤
      mass X Y Z p + ‖discrepancy A B C X Y Z p‖^2 / n := by
    apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
    simp only [extra,mass,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hn.le]
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖target X Y Z p‖ -
      ‖discrepancy A B C X Y Z p‖)]) hn.le
  linarith only [h,h']


#print axioms dominate
#print axioms energyBound
#print axioms dominatePoint
end
end GrowthTriple
