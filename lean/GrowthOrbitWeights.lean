import GrowthOrbitShift

/-! Marginal weight and energy on a tested wire. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)
variable [Field K] [DecidableEq K] {J : Type} [Fintype J] [Nonempty J]
    {v : K × K → K → ℂ}
local notation "D" => J × K × K
local notation "m" => (Fintype.card J:ℝ)
variable (X Y Z : J → K) (u : K → ℂ)
local notation "f" => family v
local notation "p" => (fun t => (n/m) * transition u (f X t))

omit [DecidableEq K] in
theorem mass (F : GrowthMub.Frame v) (hu : ∑ i, ‖u i‖^2 = 1) :
    ∑ t, p t = n^2 := by
  have hm : 0 < m := by positivity
  rw [← Finset.mul_sum,total X F u hu]
  field_simp

omit [DecidableEq K] in
theorem cost (F : GrowthMub.Frame v) (hu : ∑ i, ‖u i‖^2 = 1) :
    ∑ t, (p t)^2 ≤ 2*n^2/m := by
  have hm : 0 < m := by positivity
  simp only [mul_pow,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (second X F u hu) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem outside (F : GrowthMub.Frame v) (hu : ∑ i, ‖u i‖^2 = 1) (a : K) :
    (∑ s, p s * (if a=s.2.1 then (0:ℝ) else (1/n)^2)) = (n-1)/n := by
  have hm : 0 < m := by positivity
  have hn : 0 < n := by positivity
  have hh (i : J) : ∑ q : K × K, p (i,q) * (if a=q.1 then (0:ℝ) else (1/n)^2)
      = n/m*((n-1)*(1/n)^2) := by
    have eq (b : K) : ∑ c, transition u (f X (i,b,c)) = 1 := by
      exact (Equiv.sum_comp (Equiv.addLeft (X i)) (fun c => transition u (v (b,c)))).trans
        (F.basis b u hu)
    rw [Fintype.sum_prod_type]
    refine Eq.trans (b := ∑ b, n/m * if a=b then (0:ℝ) else (1/n)^2) ?_ ?_
    · refine sum_congr rfl fun b _ => ?_
      change (∑ c, n/m * transition u (f X (i,b,c)) * if a=b then (0:ℝ) else (1/n)^2) = _
      rw [← Finset.sum_mul,← Finset.mul_sum,eq,mul_one]
    rw [← Finset.mul_sum]
    congr 1
    have ee (b : K) : (if a=b then (0:ℝ) else (1/n)^2) =
        (1/n)^2 - if a=b then (1/n)^2 else 0 := by split <;> simp
    simp only [ee,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,
      ite_true]
    ring
  rw [Fintype.sum_prod_type]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  field_simp

#print axioms mass
#print axioms cost
#print axioms outside
end
end GrowthOrbit
