import GrowthFusionTent

/-! A capped integer ramp splits into a triangular kernel and
individual exponentially decaying levels. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section


theorem series (N : ℕ) :
    (∑ j ∈ range N, 2*(j:ℝ)*exp (-(j:ℝ))) ≤ 4 := by
  suffices hh : (∑ j ∈ range N, 2*(j:ℝ)*exp (-(j:ℝ))) +
      4*((N:ℝ)+1)*exp (-(N:ℝ)) ≤ 4 from
    (le_add_of_nonneg_right (by positivity)).trans hh
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ,neg_add,exp_add]
    have h : exp (-1) ≤ 1/2 := by
      rw [exp_neg]
      apply (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr
      linarith [add_one_le_exp 1]
    have he := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 4*((N:ℝ)+1+1)*exp (-(N:ℝ)) by positivity)
    linarith only [he,ih]

def spill (d j : ℕ) : ℕ := d+j-(d-j)

theorem split (x : ℤ) (d K : ℕ) (hk : x.toNat < K) :
    x.toNat = (d - (x-d).natAbs) +
      ∑ j ∈ range K, if x=(d:ℤ)+j then spill d j else 0 := by
  by_cases h : d ≤ x
  · have he (j : ℕ) : x=(d:ℤ)+j ↔ (x-d).toNat = j := by omega
    simp_rw [he]
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (by omega))]
    unfold spill
    omega
  rw [sum_eq_zero (fun j _ => ite_eq_right (by omega))]
  omega

variable {I : Type} [Fintype I]

def tilt (f : I → ℂ) (a : I → ℤ) (i : I) := (exp (a i) : ℂ)*f i

theorem level {f : I → ℂ} {a : I → ℤ} {H : ℝ} (h : Harm (tilt f a) a H) (r : ℤ) :
    ‖∑ i, if a i = r then f i else 0‖ ≤ exp (-(r:ℝ)) * H := by
  have he (i) : (exp (-(r:ℝ)) : ℂ) * (if a i=r then tilt f a i else 0) =
      if a i=r then f i else 0 := by
    split
    · rw [tilt,‹a i = r›,← mul_assoc,← Complex.ofReal_mul,← exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one,one_mul]
    exact mul_zero _
  simp_rw [← he]
  rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (h.band r) (exp_pos _).le

theorem ramp {f : I → ℂ} {a : I → ℤ} {G H : ℝ} (h0 : 0 ≤ H)
    (hg : Harm f a G) (hh : Harm (tilt f a) a H) (d : ℕ) :
    ‖∑ i, f i * ((a i).toNat:ℂ)‖ ≤ d*G + 4*(exp (-(d:ℝ))*H) := by
  let K := (∑ i, (a i).toNat)+1
  have hk (i : I) : (a i).toNat < K := Nat.lt_succ_of_le
    (single_le_sum (f:=fun i => (a i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have he (i : I) : f i * ((a i).toNat:ℂ) =
      f i * ((d-(a i-d).natAbs:ℕ):ℂ) +
        ∑ j ∈ range K, (spill d j:ℂ) * (if a i=(d:ℤ)+j then f i else 0) := by
    rw [split (a i) d K (hk i),Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  simp_rw [he]
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=range K)]
  refine (norm_add_le _ _).trans (add_le_add ((hg.shift d).tent d)
    ((norm_sum_le _ _).trans ?_))
  apply le_trans _ (mul_le_mul_of_nonneg_right (series K) (by positivity : 0 ≤ exp (-(d:ℝ))*H))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum,norm_mul,Complex.norm_natCast]
  have hs : (spill d j:ℝ) ≤ 2*j := by
    exact_mod_cast (show spill d j ≤ 2*j by unfold spill; omega)
  apply (mul_le_mul hs (level hh ((d:ℤ)+j)) (norm_nonneg _) (by positivity)).trans_eq
  push_cast
  rw [neg_add,exp_add]
  ring

#print axioms series
#print axioms ramp
end
end GrowthFusion.Filter
