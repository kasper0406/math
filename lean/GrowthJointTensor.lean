import GrowthJointTent

/-! A flag-weight inequality for a sum of phase-bounded arrays. -/
namespace GrowthJoint.Fejer
open Finset
open scoped ComplexConjugate
noncomputable section

variable {I τ : Type*} [Fintype I] [Fintype τ]
local notation "P" => I × I × I


def PhaseBound (f : P → ℂ) (G : ℝ) : Prop :=
  ∀ x y z : I → ℂ, (∀ i, ‖x i‖ = 1) → (∀ i, ‖y i‖ = 1) → (∀ i, ‖z i‖ = 1) →
    ‖∑ p : P, f p * (x p.1 * y p.2.1 * z p.2.2)‖ ≤ G

def charge (a b c : I → ℝ) (p : P) := a p.1 + b p.2.1 + c p.2.2

omit [Fintype τ] in
theorem atom (f : P → ℂ) {G : ℝ} (hf : PhaseBound f G)
    (a b c : I → ℝ) (α β γ d : ℝ)
    (hs : ∀ p, f p ≠ 0 → α ≤ a p.1 ∧ β ≤ b p.2.1 ∧ γ ≤ c p.2.2) :
    ‖∑ p, f p * (max (d - charge a b c p) 0 : ℝ)‖ ≤
      max (d - (α+β+γ)) 0 * G := by
  let x := fun i => max (a i - α) 0
  let y := fun j => max (b j - β) 0
  let z := fun k => max (c k - γ) 0
  let D := max (d - (α+β+γ)) 0
  have he (p : P) : f p * (max (d - charge a b c p) 0 : ℝ) =
      f p * (max (D - (x p.1 + y p.2.1 + z p.2.2)) 0 : ℝ) := by
    by_cases hz : f p = 0
    · simp [hz]
    obtain ⟨ha,hb,hc⟩ := hs p hz
    unfold charge D x y z
    rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr hc)]
    rcases le_total (α+β+γ) d with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      congr 3
      ring
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (by linarith : d-(a p.1+b p.2.1+c p.2.2) ≤ 0),
      max_eq_right (by linarith)]
  simp_rw [he]
  refine real_bound f (fun p => x p.1) (fun p => y p.2.1) (fun p => z p.2.2)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    (le_max_right _ _) ?_
  intro k u hu
  simp only [pow_add]
  exact hf (fun i => u^k (x i)) (fun j => u^k (y j)) (fun l => u^k (z l))
    (fun _ => by simp [norm_pow,hu]) (fun _ => by simp [norm_pow,hu])
    (fun _ => by simp [norm_pow,hu])

theorem aggregate (μ : P → ℝ) (f : τ → P → ℂ) (G : τ → ℝ)
    (hex : ∀ p, ∑ t, f t p = (μ p:ℂ)) (hn : ∀ p, 0 ≤ μ p)
    (hf : ∀ t, PhaseBound (f t) (G t))
    (a b c : I → ℝ) (α β γ : τ → ℝ) (d : ℝ)
    (hs : ∀ t p, f t p ≠ 0 → α t ≤ a p.1 ∧ β t ≤ b p.2.1 ∧ γ t ≤ c p.2.2) :
    ∑ p, μ p * (d - charge a b c p) ≤
      ∑ t, max (d - (α t + β t + γ t)) 0 * G t := by
  let w := fun p => max (d - charge a b c p) 0
  have he : (∑ p, μ p * w p : ℝ) = Complex.re (∑ t, ∑ p, f t p * (w p:ℂ)) := by
    rw [sum_comm]
    simp only [← sum_mul,hex,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]
  calc
    _ ≤ ∑ p, μ p * w p := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hn p)
    _ = _ := he
    _ ≤ _ := (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun t _ => atom _ (hf t) a b c (α t) (β t) (γ t) d (hs t)))

def Balanced (μ : P → ℝ) (n : ℝ) : Prop :=
  (∀ i, ∑ j, ∑ k, μ (i,j,k) = n) ∧ (∀ j, ∑ i, ∑ k, μ (i,j,k) = n) ∧
  (∀ k, ∑ i, ∑ j, μ (i,j,k) = n)

omit [Fintype τ] in
theorem marginals (μ : P → ℝ) {n : ℝ} (hm : Balanced μ n)
    (a b c : I → ℝ) (d : ℝ) :
    ∑ p, μ p * (d - charge a b c p) =
      (Fintype.card I : ℝ) * n*d - n*((∑ i, a i)+(∑ i, b i)+(∑ i, c i)) := by
  have e0 : ∑ p, μ p = (Fintype.card I : ℝ)*n := by
    simp [Fintype.sum_prod_type,hm.1]
  have e1 : ∑ p, μ p * a p.1 = n * ∑ i, a i := by
    simp only [Fintype.sum_prod_type,← sum_mul,hm.1,mul_sum]
  have e2 : ∑ p, μ p * b p.2.1 = n * ∑ i, b i := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [← sum_mul,hm.2.1,mul_sum]
  have e3 : ∑ p, μ p * c p.2.2 = n * ∑ i, c i := by
    have hu (i : I) := sum_comm (s:=univ) (t:=univ) (f:=fun j k => μ (i,j,k) * c k)
    simp only [Fintype.sum_prod_type,hu]
    rw [sum_comm]
    simp only [← sum_mul,hm.2.2,mul_sum]
  simp only [charge,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,e0,e1,e2,e3]

theorem flag (μ : P → ℝ) (f : τ → P → ℂ) (G : τ → ℝ)
    (hex : ∀ p, ∑ t, f t p = (μ p:ℂ)) (hn : ∀ p, 0 ≤ μ p)
    (hf : ∀ t, PhaseBound (f t) (G t)) {n : ℝ} (hm : Balanced μ n)
    (a b c : I → ℝ) (α β γ : τ → ℝ) (d : ℝ)
    (hs : ∀ t p, f t p ≠ 0 → α t ≤ a p.1 ∧ β t ≤ b p.2.1 ∧ γ t ≤ c p.2.2) :
    (Fintype.card I : ℝ) * n*d ≤ n*((∑ i, a i)+(∑ i, b i)+(∑ i, c i)) +
      ∑ t, max (d - (α t + β t + γ t)) 0 * G t := by
  have h := aggregate μ f G hex hn hf a b c α β γ d hs
  rw [marginals μ hm] at h
  linarith only [h]

#print axioms atom
#print axioms flag
end
end GrowthJoint.Fejer
