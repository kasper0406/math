import GrowthFusionLatin

/-! Several disjoint translates of a Latin square. A family of distinct
nonzero terms can pass the caps at exactly the desired size. -/
namespace GrowthLatin
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι)

def first (t : T) := ((n/m:ℝ):ℂ) • (GrowthFilter.unit t.2 : Matrix ι ι ℂ)
def y (j : J) : I ≃ I where
  toFun t := (t.2,t.1+t.2+s j)
  invFun u := (u.2-s j-u.1,u.1)
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp
def z (j : J) : I ≃ I where
  toFun t := (t.1+t.2+s j,t.1)
  invFun u := (u.2,u.1-s j-u.2)
  left_inv t := by ext <;> simp [add_sub_cancel_left]
  right_inv t := by ext <;> simp [add_sub_cancel]

def second (t : T) : Matrix ι ι ℂ := GrowthFilter.unit (y s t.1 t.2)
def third (t : T) : Matrix ι ι ℂ := GrowthFilter.unit (z s t.1 t.2)
def prob (_ : T) : ℝ := 1/(n^2*m)

omit [AddCommGroup ι] [Nonempty J] in
theorem scaled (L : U) (t : T) :
    ‖L * column (flat first t)‖ = (n/m) * ‖L * column (flat GrowthFilter.unit t.2)‖ := by
  have he : column (flat first t) = ((n/m:ℝ):ℂ) • column (flat GrowthFilter.unit t.2) := by
    ext i j : 1
    rfl
  rw [he,Matrix.mul_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ n/m)]

omit [DecidableEq ι] in
theorem mass : ∑ t : T, prob t = 1 := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by exact_mod_cast Fintype.card_pos
  simp only [prob,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  field_simp

omit [Nonempty J] in
theorem price (t : T) : growth (first t) (second s t) (third s t) = n/m := by
  simp only [growth,first,second,third,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n/m),GrowthFilter.unit_norm,mul_one]

theorem test : Witness first (second s) (third s) prob (log (n^3)) := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hj : 0 < m := by exact_mod_cast Fintype.card_pos
  refine ⟨mass,fun _ => by unfold prob; positivity,?_⟩
  intro L P Q hl hp hq
  obtain ⟨a,ha,hl'⟩ := basis L hl
  obtain ⟨b,hb,hp'⟩ := basis P hp
  obtain ⟨c,hc,hq'⟩ := basis Q hq
  let v (t : T) := log (n/m) + a t.2 + b (y s t.1 t.2) + c (z s t.1 t.2)
  have he (t : T) : exp (v t) ≤ cost first (second s) (third s) L P Q t := by
    simp only [v,cost,exp_add,exp_log (div_pos hn hj),scaled]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hl' t.2) (div_pos hn hj).le)
      (hp' _) (by positivity) (by positivity)) (hq' _) (by positivity) (by positivity)
  refine ⟨fun i _ => (exp_pos _).trans_le (he i),?_⟩
  have hm := sum_le_sum (s:=univ) (fun t _ => mul_le_mul_of_nonneg_left
    (log_le_log (exp_pos _) (he t)) (show 0 ≤ prob t by unfold prob; positivity))
  apply le_trans _ (add_le_add le_rfl hm)
  simp only [GrowthFraction.entropy,Real.log_exp,v,mul_add,sum_add_distrib,← sum_mul,mass,one_mul]
  have hw (f : T → ℝ) : ∑ t, prob t * f t = (1/(n^2*m))*∑ t, f t := by simp [prob,mul_sum]
  have h1 (j : J) : ∑ i : I, b (y s j i) = 0 := (Equiv.sum_comp (y s j) b).trans hb
  have h2 (j : J) : ∑ i : I, c (z s j i) = 0 := (Equiv.sum_comp (z s j) c).trans hc
  rw [hw (fun t => a t.2),hw (fun t => b (y s t.1 t.2)),hw (fun t => c (z s t.1 t.2))]
  have h3 : ∑ t : T, prob t * log (prob t) = log (1/(n^2*m)) := by
    have hg := congrArg (fun u : ℝ => u*log (1/(n^2*m))) (mass (ι:=ι) (J:=J))
    simpa only [sum_mul,one_mul,prob] using hg
  rw [h3,log_div one_ne_zero (by positivity),log_one,log_mul (by positivity) hj.ne',
    log_div hn.ne' hj.ne',log_pow,log_pow]
  simp only [Fintype.sum_prod_type (α₁ := J),ha,h1,h2,sum_const_zero]
  push_cast
  linarith

#print axioms test
end
end GrowthLatin
