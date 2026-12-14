import GrowthCircuitWalsh

/-! A bounded real scalar is the average of two unit phases times
the entry budget. The two choices are made separately on each leg. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

def ph (x : ℝ) (b : Bool) : ℂ :=
  ⟨x,if b then Real.sqrt (1-x^2) else -Real.sqrt (1-x^2)⟩

theorem ph_norm (x : ℝ) (h : |x| ≤ 1) (b : Bool) : ‖ph x b‖ = 1 := by
  have hh : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  cases b <;> simp only [ph,ite_true,Bool.false_eq_true,ite_false,neg_sq,← sq,
    Real.sq_sqrt hh] <;> ring

def sides (x a : ℝ) (b : Bool) := ph (x/a) b

theorem sides_norm {x a : ℝ} (h : |x| ≤ a) (b : Bool) : ‖sides x a b‖ = 1 := by
  apply ph_norm
  rcases ((abs_nonneg x).trans h).eq_or_lt with ha|ha
  · simp [← ha]
  · rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]; exact h

theorem avg {x a : ℝ} (h : |x| ≤ a) :
    (∑ b, (a : ℂ) / 2 * sides x a b) = x := by
  rcases ((abs_nonneg x).trans h).eq_or_lt with ha|ha
  · have hx : x = 0 := abs_eq_zero.mp (le_antisymm (h.trans ha.ge) (abs_nonneg x))
    simp [← ha,hx]
  rw [← mul_sum,Fintype.sum_bool]
  have he : sides x a true + sides x a false = (2:ℂ) * (x/a : ℝ) := by
    apply Complex.ext <;> simp [sides,ph]; ring
  rw [he,Complex.ofReal_div]
  have hz : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

theorem product {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) :
    ∑ i : Bool × Bool × Bool, ((a*b*c/8 : ℝ) : ℂ) *
      (sides x a i.1 * (sides y b i.2.1 * sides z c i.2.2)) = ((x * (y*z) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul x,Complex.ofReal_mul y,← avg hx,← avg hy,← avg hz]
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  push_cast
  ring

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]

def Dense (w : A → ℝ) (X Y Z : A → Matrix H H ℂ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ (∀ t i j, ‖X t i j‖ = 1) ∧
  (∀ t i j, ‖Y t i j‖ = 1) ∧ (∀ t i j, ‖Z t i j‖ = 1) ∧
  ∑ t, (w t : ℂ) • term (X t) (Y t) (Z t) = 1

abbrev Eight (A : Type) := A × Bool × Bool × Bool

def phRow (x : Matrix H H ℝ) (a : ℝ) (b : Bool) : Matrix H H ℂ :=
  Matrix.of fun i j => sides (x i j) a b

omit [Fintype H] in
theorem convert (X Y Z : A → Matrix H H ℝ) (a b c : A → ℝ)
    (hx : ∀ t i j, |X t i j| ≤ a t) (hy : ∀ t i j, |Y t i j| ≤ b t)
    (hz : ∀ t i j, |Z t i j| ≤ c t) (hn : ∀ t, 0 ≤ a t * b t * c t)
    (hid : ∑ t, term (X t) (Y t) (Z t) = 1) :
    ∃ (w : Eight A → ℝ) (F G K : Eight A → Matrix H H ℂ),
      Dense w F G K ∧ (∑ s, w s) = ∑ t, a t * b t * c t := by
  let w (s : Eight A) := a s.1 * b s.1 * c s.1 / 8
  let F (s : Eight A) := phRow (X s.1) (a s.1) s.2.1
  let G (s : Eight A) := phRow (Y s.1) (b s.1) s.2.2.1
  let K (s : Eight A) := phRow (Z s.1) (c s.1) s.2.2.2
  refine ⟨w,F,G,K,⟨fun s => div_nonneg (hn s.1) (by norm_num),
    fun s i j => sides_norm (hx s.1 i j) _,fun s i j => sides_norm (hy s.1 i j) _,
    fun s i j => sides_norm (hz s.1 i j) _,?_⟩,?_⟩
  · ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    have hu := congrArg (fun M => M (i,j,k) (l,m,n)) hid
    simp only [Matrix.sum_apply,term_apply] at hu
    rw [Fintype.sum_prod_type,Matrix.sum_apply]
    have ht (t : A) :
        (∑ r : Bool × Bool × Bool, ((w (t,r) : ℂ) • term (F (t,r)) (G (t,r)) (K (t,r))) (i,j,k) (l,m,n)) =
        ((X t i m * (Y t j n * Z t k l) : ℝ) : ℂ) := by
      simp only [w,F,G,K,Matrix.smul_apply,smul_eq_mul,term_apply]
      exact product (hx t i m) (hy t j n) (hz t k l)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at ht ⊢
    rw [sum_congr rfl (fun t _ => ht t),← Complex.ofReal_sum,hu]
    simp [Matrix.one_apply,apply_ite Complex.ofReal]
  · simp only [w,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    exact sum_congr rfl fun t _ => by push_cast; ring

#print axioms convert
end
end GrowthCircuit
