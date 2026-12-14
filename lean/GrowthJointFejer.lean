import Mathlib.RingTheory.RootsOfUnity.Complex
import GrowthJointCert

/-! A finite phase average implements the triangular cutoff of
nonnegative integer frequencies. No continuum Fourier inversion is needed. -/
namespace GrowthJoint.Fejer
open Finset
open scoped ComplexConjugate
noncomputable section

theorem ortho {N : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u N)
    (a b : ℕ) (ha : a < N) (hb : b < N) :
    (∑ k ∈ range N, (u^k)^a * conj ((u^k)^b)) = if a=b then (N:ℂ) else 0 := by
  have hn : N ≠ 0 := by omega
  have he (k : ℕ) : (u^k)^a * conj ((u^k)^b) = (u^a / u^b)^k := by
    have hh : ‖(u^k)^b‖ = 1 := by simp [norm_pow,hu.norm'_eq_one hn]
    rw [← Complex.inv_eq_conj hh,div_pow,div_eq_mul_inv,pow_right_comm u k a,pow_right_comm u k b]
  simp_rw [he]
  have h0 := hu.ne_zero hn
  by_cases hab : a=b
  · subst b
    simp [div_self (pow_ne_zero a h0)]
  have he' : u^a / u^b ≠ 1 :=
    fun h => hab (hu.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero b h0)).mp h))
  rw [ite_eq_right hab,geom_sum_eq he',div_pow,pow_right_comm u a N,pow_right_comm u b N,
    hu.pow_eq_one,one_pow,one_pow,div_one,sub_self,zero_div]

def weight (d : ℕ) (z : ℂ) : ℝ := ‖∑ j ∈ range d, z^j‖^2

theorem weight_eq (d : ℕ) (z : ℂ) (a : ℕ) :
    (weight d z : ℂ)*z^a = ∑ i ∈ range d, ∑ j ∈ range d, z^(i+a) * conj (z^j) := by
  rw [weight,Complex.sq_norm,← Complex.mul_conj,map_sum]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add]; ring

theorem kernel {N : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u N)
    (d a : ℕ) (ha : d+a ≤ N) :
    (∑ k ∈ range N, (weight d (u^k):ℂ)*(u^k)^a) = (N:ℂ) * (d-a : ℕ) := by
  simp_rw [weight_eq]
  rw [sum_comm]
  have hh (i : ℕ) (hi : i ∈ range d) :
      ∑ k ∈ range N, ∑ j ∈ range d, (u^k)^(i+a) * conj ((u^k)^j) =
        if i ∈ range (d-a) then (N:ℂ) else 0 := by
    rw [sum_comm]
    have ht := mem_range.mp hi
    have he (j : ℕ) (hj : j ∈ range d) :=
      ortho hu (i+a) j (by omega) (by have := mem_range.mp hj; omega)
    rw [sum_congr rfl he,sum_ite_eq]
    simp only [mem_range]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl hh,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (range_mono (Nat.sub_le d a))]
  simp [mul_comm]

theorem total {N : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u N)
    (d : ℕ) (hd : d ≤ N) : (∑ k ∈ range N, weight d (u^k)) = (N:ℝ) * d := by
  have h := kernel hu d 0 (by omega)
  simpa using congrArg Complex.re h

variable {I : Type*} [Fintype I]

theorem bound (f : I → ℂ) (a : I → ℕ) (d : ℕ) {G : ℝ}
    (h : ∀ z : ℂ, ‖z‖=1 → ‖∑ i, f i * z^(a i)‖ ≤ G) :
    ‖∑ i, f i * ((d - a i : ℕ) : ℂ)‖ ≤ d*G := by
  let N := d + ∑ i, a i + 1
  have hn : 0 < N := by unfold N; omega
  have hd : d ≤ N := by unfold N; omega
  have ha (i : I) : d+a i ≤ N := by
    have he : a i ≤ ∑ j, a j := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold N
    omega
  let u := Complex.exp (2 * Real.pi * Complex.I / N)
  have hu : IsPrimitiveRoot u N := Complex.isPrimitiveRoot_exp N hn.ne'
  have he : (N:ℂ) * (∑ i, f i * ((d-a i : ℕ) : ℂ)) =
      ∑ k ∈ range N, (weight d (u^k) : ℂ) * ∑ i, f i * (u^k)^(a i) := by
    simp only [mul_sum]
    rw [sum_comm (s:=range N)]
    exact sum_congr rfl fun i _ => by
      rw [mul_left_comm,← kernel hu d (a i) (ha i),mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  rw [← Complex.norm_natCast N,← norm_mul,he,Complex.norm_natCast,← mul_assoc,← total hu d hd,
    sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have hw : 0 ≤ weight d (u^k) := sq_nonneg _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h _ (by simp [norm_pow,hu.norm'_eq_one hn.ne'])) hw

#print axioms bound
end
end GrowthJoint.Fejer
