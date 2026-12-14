import GrowthHeavyBound
import GrowthPruneSigns

/-! A diagonal packet with a large center coefficient. There are r
ordinary directions and a single special direction. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual GrowthFrame Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

abbrev Side (ι : Type*) := Option (Option ι)
abbrev Rows (ι : Type*) := Signs.Rows (Option ι)
abbrev Labels (ι : Type*) := Signs.Labels (Option ι)

def n (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι + 2
theorem n_card (ι : Type*) [Fintype ι] : (Fintype.card (Side ι) : ℝ) = n ι := by
  simp [Side,Fintype.card_option,n]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def d (h : Option ι) : ℝ := h.elim (n ι)⁻¹ (fun _ => 1)
def K (h : Option ι) : ℝ := h.elim ((n ι)^3) (fun _ => 1)
def q (h : Option ι) : ℝ :=
  h.elim (Real.sqrt ((1+d h^2)^3))⁻¹ (fun _ => Signs.q)

omit [DecidableEq ι] in
theorem d_pos (h : Option ι) : 0 < d h := by
  cases h <;> simp [d,n]; positivity

omit [DecidableEq ι] in
theorem d_le (h : Option ι) : d h ≤ 1 := by
  cases h
  · change (n ι)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)])
  · exact le_rfl

omit [DecidableEq ι] in
theorem K_pos (h : Option ι) : 0 < K h := by
  cases h <;> simp [K,n]; positivity

omit [DecidableEq ι] in
theorem Kd (h : Option ι) : K h * d h^3 = 1 := by
  cases h
  · change n ι ^ 3 * ((n ι)⁻¹)^3 = 1
    rw [inv_pow,mul_inv_cancel₀ (by unfold n; positivity)]
  · norm_num [K,d]

omit [DecidableEq ι] in
theorem q_pos (h : Option ι) : 0 < q h := by
  cases h <;> simp [q,Signs.q]; positivity

omit [DecidableEq ι] in
theorem q_sq (h : Option ι) : q h ^ 2 * (1+d h ^ 2)^3 = 1 := by
  cases h
  · change (Real.sqrt ((1+d (none : Option ι)^2)^3))⁻¹ ^ 2 * _ = 1
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  · simp [q,d]
    linarith only [Signs.q_sq]

omit [DecidableEq ι] in
theorem q_bounds (h : Option ι) : 1/4 ≤ q h ∧ q h ≤ 1 := by
  have hd : d h^2 ≤ 1 := by nlinarith [d_pos h,d_le h]
  have hl : 1 ≤ (1+d h^2)^3 := one_le_pow₀ (by nlinarith)
  have hu : (1+d h^2)^3 ≤ 8 := by
    calc
      _ ≤ (2:ℝ)^3 := by gcongr; linarith
      _ = 8 := by norm_num
  constructor
  · nlinarith only [q_pos h,q_sq h,mul_le_mul_of_nonneg_left hu (sq_nonneg (q h))]
  · nlinarith only [q_sq h,mul_le_mul_of_nonneg_left hl (sq_nonneg (q h))]

def X (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (Rows ι) (Labels ι) ℝ :=
  Matrix.of fun z t => match t with
    | none => -Signs.D none z
    | some (h,a,b) => q h * Signs.factor h (Signs.sign a*d h) z.1 *
        Signs.factor h (Signs.sign b*d h) z.2.1 *
        Signs.factor h (Signs.sign a*Signs.sign b*d h) z.2.2

def w (ι : Type*) [Fintype ι] : Matrix (Labels ι) Unit ℝ :=
  Matrix.of fun t _ => match t with
    | none => n ι ^ 3 + (Fintype.card ι : ℝ) - 1
    | some (h,_,_) => K h / (4*q h)

omit [DecidableEq ι] in
theorem w_pos (t : Labels ι) : 0 < w ι t () := by
  cases t with
  | none =>
    change 0 < n ι ^ 3 + (Fintype.card ι : ℝ) - 1
    have hc := Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)
    have hn : 2^3 ≤ n ι ^ 3 := by gcongr; unfold n; linarith
    linarith
  | some t =>
    obtain ⟨h,a,b⟩ := t
    exact div_pos (K_pos h) (mul_pos (by norm_num) (q_pos h))

theorem orbit (h : Option ι) (z : Rows ι) :
    ∑ a : Bool, ∑ b : Bool, X ι z (some (h,a,b)) =
      (4*q h) * (Signs.D none z + d h^3 * Signs.D (some h) z) := by
  obtain ⟨i,j,k⟩ := z
  have he (m : Side ι) : Signs.D m (i,j,k) =
      (if i=m then (1:ℝ) else 0)*(if j=m then 1 else 0)*(if k=m then 1 else 0) := by
    by_cases hi : i=m <;> by_cases hj : j=m <;> by_cases hk : k=m <;> simp [Signs.D,hi,hj,hk]
  simp only [Fintype.sum_bool,X,Matrix.of_apply,Signs.factor,Signs.sign,Bool.false_eq_true,
    ite_false,ite_true,he]
  ring

theorem weighted (h : Option ι) (z : Rows ι) :
    ∑ a : Bool, ∑ b : Bool, X ι z (some (h,a,b)) * w ι (some (h,a,b)) () =
      K h * Signs.D none z + Signs.D (some h) z := by
  simp only [w,Matrix.of_apply,← Finset.sum_mul,orbit]
  rw [mul_comm (4*q h),mul_assoc,mul_div_cancel₀ _ (by have := q_pos h; positivity)]
  rw [mul_comm _ (K h),mul_add,← mul_assoc,Kd,one_mul]

theorem exact_diagonal : X ι * w ι = Signs.T (Option ι) := by
  ext z t
  cases t
  rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,weighted,sum_add_distrib,← Finset.sum_mul,
    Signs.T,Matrix.of_apply,Fintype.sum_option]
  simp only [K,Option.elim_none,Option.elim_some,sum_const,card_univ,nsmul_eq_mul,mul_one]
  change -Signs.D none z * (n ι ^ 3 + (Fintype.card ι : ℝ)-1) + _ = _
  ring

theorem factor_norm (h : Option ι) (a : ℝ) (ha : a^2=1) :
    ∑ i : Side ι, (Signs.factor h (a*d h) i)^2 = 1+d h^2 := by
  rw [Fintype.sum_option,sum_eq_single h]
  · simp [Signs.factor,mul_pow,ha]
  · intro j _ hj
    simp [Signs.factor,hj]
  · simp

theorem column_norm (t : Labels ι) : ∑ z, (X ι z t)^2 = 1 := by
  cases t with
  | none =>
    rw [sum_eq_single (none,none,none)]
    · simp [X,Signs.D]
    · intro z _ hz
      simp [X,Signs.D,hz]
    · simp
  | some t =>
    obtain ⟨h,a,b⟩ := t
    have ha : Signs.sign a ^ 2 = 1 := by cases a <;> simp [Signs.sign]
    have hb : Signs.sign b ^ 2 = 1 := by cases b <;> simp [Signs.sign]
    have hc : (Signs.sign a*Signs.sign b)^2 = 1 := by rw [mul_pow,ha,hb,one_mul]
    rw [show (∑ z, X ι z (some (h,a,b)) ^ 2) =
      q h^2 * (∑ i, Signs.factor h (Signs.sign a*d h) i ^ 2) *
        (∑ j, Signs.factor h (Signs.sign b*d h) j ^ 2) *
        (∑ k, Signs.factor h (Signs.sign a*Signs.sign b*d h) k ^ 2) from ?_]
    · rw [factor_norm h _ ha,factor_norm h _ hb,factor_norm h _ hc]
      linarith only [q_sq h]
    · simp only [Rows,Signs.Rows,Fintype.sum_prod_type,X,Matrix.of_apply,mul_pow]
      simp only [← Finset.mul_sum,← Finset.sum_mul]

#print axioms column_norm
#print axioms exact_diagonal
end
end GrowthHeavy
