import GrowthHeavySigns

/-! Spectral response of the unbalanced packet. The ordinary packets
alone suffice for the approximate dependence. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual GrowthFrame Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def G (ι : Type*) [Fintype ι] [DecidableEq ι] := (X ι)ᴴ * X ι
def b (ι : Type*) [Fintype ι] [DecidableEq ι] := (X ι)ᴴ * Signs.T (Option ι)

def u (ι : Type*) [Fintype ι] : Matrix (Labels ι) Unit ℝ :=
  Matrix.of fun t _ => match t with
    | none => 1
    | some (h,_,_) => q h * (d h^3-1)

def f (ι : Type*) [Fintype ι] : Matrix (Labels ι) Unit ℝ :=
  Matrix.of fun t _ => match t with
    | some (some _,_,_) => 2 * Signs.q / Fintype.card ι
    | _ => 0

theorem gram_e (t : Labels ι) :
    (G ι * Signs.e (Option ι)) t () = -X ι (none,none,none) t := by
  have he (z : Rows ι) : (X ι * Signs.e (Option ι)) z () = -Signs.D none z := by
    simp [Signs.e,basisLabel,Matrix.mul_apply,mul_ite,X]
  rw [G,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [he,conjTranspose_apply,star_trivial,Signs.D]
  simp [mul_ite]

theorem response (t : Labels ι) :
    b ι t () = ∑ i : Side ι, X ι (i,i,i) t := by
  rw [b,Matrix.mul_apply]
  simp only [Signs.T,Matrix.of_apply,Finset.mul_sum,conjTranspose_apply,star_trivial]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Signs.D,mul_ite]

theorem b_formula : b ι = u ι - (2 : ℝ) • (G ι * Signs.e (Option ι)) := by
  ext t x
  cases x
  rw [Matrix.sub_apply,Matrix.smul_apply,gram_e,response,Fintype.sum_option]
  cases t with
  | none => simp [u,X,Signs.D]; ring
  | some t =>
    obtain ⟨h,a,c⟩ := t
    rw [sum_eq_single h]
    · cases a <;> cases c <;> simp [u,X,Signs.factor,Signs.sign] <;> ring
    · intro j _ hj
      simp [X,Signs.factor,hj]
    · simp

omit [DecidableEq ι] in
theorem u_norm : ‖u ι‖^2 ≤ 5 := by
  let h : Option ι := none
  have hd : d h^3 ≤ 1 := pow_le_one₀ (d_pos h).le (d_le h)
  have he : |q h * (d h^3-1)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (q_pos h),abs_of_nonpos (sub_nonpos.mpr hd)]
    have h0 := pow_nonneg (d_pos h).le 3
    exact (mul_le_mul (q_bounds h).2 (by linarith : -(d h^3-1) ≤ 1)
      (by linarith) zero_le_one).trans_eq (one_mul _)
  have hs : (q h*(d h^3-1))^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) he
  rw [GrowthAlignment.rowSquare,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_unique,u,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    Real.norm_eq_abs,sq_abs,one_pow]
  have h1 (j : ι) : d (some j) = 1 := rfl
  simp [h1]
  dsimp only [h] at hs
  linarith only [hs]

omit [DecidableEq ι] in
theorem f_norm (hr : 0 < (Fintype.card ι : ℝ)) :
    ‖f ι‖^2 = 2/(Fintype.card ι : ℝ) := by
  rw [GrowthAlignment.rowSquare,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_option]
  simp [f]
  field_simp
  rw [sq_abs]
  linarith only [Signs.q_sq]

theorem average (hr : 0 < (Fintype.card ι : ℝ)) (z : Rows ι) :
    (X ι * (Signs.e (Option ι) + f ι)) z () =
      (∑ i : ι, Signs.D (some (some i)) z) / Fintype.card ι := by
  rw [Matrix.mul_add,Matrix.add_apply]
  have he : (X ι * Signs.e (Option ι)) z () = -Signs.D none z := by
    simp [Signs.e,basisLabel,Matrix.mul_apply,mul_ite,X]
  rw [he,Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_option]
  have ha (i : ι) :
      ∑ a : Bool, ∑ c : Bool, X ι z (some (some i,a,c)) * f ι (some (some i,a,c)) () =
        (Signs.D none z + Signs.D (some (some i)) z)/Fintype.card ι := by
    simp only [f,Matrix.of_apply,← Finset.sum_mul,orbit]
    change 4*Signs.q * (Signs.D none z + 1^3 * Signs.D (some (some i)) z) *
      (2*Signs.q/Fintype.card ι) = _
    field_simp
    linear_combination (Signs.D none z + Signs.D (some (some i)) z) * Signs.q_sq
  simp only [Fintype.sum_prod_type,ha]
  simp only [f,Matrix.of_apply,mul_zero,sum_const_zero,zero_add,← Finset.sum_div,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem gram_average (hr : 0 < (Fintype.card ι : ℝ)) :
    ((Signs.e (Option ι)+f ι)ᴴ * (G ι * (Signs.e (Option ι)+f ι))).trace =
      1 / Fintype.card ι := by
  let v := Signs.e (Option ι)+f ι
  have hh (i : ι) :
      ∑ z : Rows ι, Signs.D (some (some i)) z * (∑ j : ι, Signs.D (some (some j)) z) = 1 := by
    rw [sum_eq_single (some (some i),some (some i),some (some i))]
    · simp only [Signs.D,ite_true,one_mul]
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · intro z _ hz
      simp [Signs.D,hz]
    · simp
  have hs : ∑ z : Rows ι, (∑ i : ι, Signs.D (some (some i)) z)^2 = Fintype.card ι := by
    simp only [sq,Finset.sum_mul]
    rw [sum_comm]
    simp only [hh,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [G,Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul]
  change ((X ι*v)ᴴ*(X ι*v)).trace = _
  have hn : ((X ι*v)ᴴ*(X ι*v)).trace = ‖X ι*v‖^2 := trace_energy (X ι*v)
  rw [hn,GrowthAlignment.rowSquare]
  simp only [Fintype.sum_unique,v,average hr,Real.norm_eq_abs,sq_abs,div_pow,← Finset.sum_div,hs]
  field_simp

theorem spike (s : ℝ) (hr : 0 < (Fintype.card ι : ℝ)) (hs : 0 < s)
    (hbig : 1024 ≤ (Fintype.card ι : ℝ)*s) (hsmall : s ≤ 1/8) :
    1/2 ≤ (small (X ι) s * b ι) none () :=
  bound (posSemidef_conjTranspose_mul_self (X ι)) _ s hr hs hbig hsmall none
    (f ι) (u ι) (b ι) (f_norm hr).le (gram_average hr).le u_norm rfl b_formula

#print axioms spike
end
end GrowthHeavy
