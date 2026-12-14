import GrowthOrbitChange

/-! Any exact correction retaining all the products has large
Euclidean coefficient growth, regardless of the correction count. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
local notation "n" => (Fintype.card K:ℝ)
local notation "m" => (Fintype.card J:ℝ)
local notation "R" => (m*n^2)
local notation "D" => J × K × K
local notation "L" => Matrix K K ℂ
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
variable (χ : AddChar K ℂ) (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (X Y Z : J → K)
local notation "f" => family (chirp χ)
variable (hxy : Function.Injective (fun j => X j - Y j))
    (hyz : Function.Injective (fun j => Y j - Z j))
    (hzx : Function.Injective (fun j => Z j - X j))
local notation "P" => probe (dict χ X Y) (dict χ Y Z) (dict χ Z X)

variable [Nonempty J]

include hχ h hxy hyz hzx in
theorem response :
    n^3 * ((1-1/n)^3 - R*(1/n)^3) ≤
      Complex.re (Pᴴ * table (n/m) (f X) (f Y) (f Z)).trace := by
  have hn : 0 < n := by positivity
  have hm : 0 < m := by positivity
  have he (t : D) : n/m * ((1-1/n)^3 - R*(1/n)^3) ≤
      Complex.re (Pᴴ * term (((n/m:ℝ):ℂ) • raw χ X Y t) (raw χ Y Z t) (raw χ Z X t)).trace := by
    have hh := hit (by positivity : 0 ≤ 1/n) (sees χ hχ h X Y hxy t)
      (sees χ hχ h Y Z hyz t) (sees χ hχ h Z X hzx t)
    rw [scaled,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← sq] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have ht := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,← mul_assoc,show m*(n*n)*(n/m)=n^3 by field_simp] at ht
  rw [table,Finset.mul_sum,trace_sum,Complex.re_sum]
  exact ht

variable {U : Type} [Fintype U]
include hχ h hxy hyz hzx in
theorem penalty (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2) (A B C : U → L)
    (he : table (n/m) (f X) (f Y) (f Z) + ∑ i, term (A i) (B i) (C i) = 1) :
    2*n^3 * ((1-1/n)^3 - 2*m/n) ≤ factor n m u * ∑ i, growth (A i) (B i) (C i) := by
  have hn : 0 < n := by positivity
  have hm : 0 < m := by positivity
  have ht : (table (n/m) (f X) (f Y) (f Z)).trace = (1:M).trace := by
    rw [(size (n/m) (f X) (f Y) (f Z) (by positivity)
      (fun t => GrowthMub.unit χ _) (fun t => GrowthMub.unit χ _)
      (fun t => GrowthMub.unit χ _)).2,trace_one]
    have hm' : (Fintype.card J:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [Fintype.card_prod,Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    field_simp
  have hh := signed (frame_bound χ hχ h X Y hxy) (frame_bound χ hχ h Y Z hyz)
    (frame_bound χ hχ h Z X hzx) _ ht _ _ (dual χ hχ h X Y Z hxy hyz hzx u hu hu') A B C he
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← sq] at hh
  have eq : 2*n^3 * ((1-1/n)^3 - 2*m/n) =
      2 * (n^3 * ((1-1/n)^3 - R*(1/n)^3) - R) := by field_simp; ring
  rw [eq]
  linarith only [hh,response χ hχ h X Y Z hxy hyz hzx]

#print axioms response
#print axioms penalty
end
end GrowthOrbit
