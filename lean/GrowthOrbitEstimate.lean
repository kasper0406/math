import GrowthOrbitWeights

/-! Uniform approximation after an arbitrary one-wire match. -/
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

variable [DecidableEq J]

theorem row (F : GrowthMub.Frame v) (hi : Function.Injective (fun j => Y j - Z j))
    (hu : ∑ i, ‖u i‖^2 = 1) (t : D) :
    (∑ s, p t * p s *
      (transition (f Y t) (f Y s) * transition (f Z t) (f Z s))) ≤
        (p t)^2 + p t * ((n-1)/n) := by
  have hn (s : D) : 0 ≤ p s := mul_nonneg (by positivity) (nonneg _ _)
  refine (sum_le_sum (s:=univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (cross Y Z F hi t s) (mul_nonneg (hn t) (hn s)))).trans_eq ?_
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true]
  rw [← sq,← outside X u F hu t.2.1, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  split <;> simp [mul_assoc]

theorem bound (F : GrowthMub.Frame v) (hi : Function.Injective (fun j => Y j - Z j))
    (hu : ∑ i, ‖u i‖^2 = 1) :
    ‖mix p (f Y) (f Z)‖^2 ≤ 2*n^2/m + (n^2-n) := by
  rw [energy]
  refine (sum_le_sum (s:=univ) (fun t _ => row X Y Z u F hi hu t)).trans ?_
  rw [sum_add_distrib,← Finset.sum_mul,mass X u F hu]
  refine add_le_add (cost X u F hu) (le_of_eq ?_)
  have hn : 0 < n := by positivity
  field_simp

def accurate (r : ℝ) (H : M) := ∀ u : K → ℂ, (∑ i, ‖u i‖^2) = 1 →
    (block H u).trace = (Fintype.card K:ℂ)^2 ∧
    ‖block H u - 1‖^2 ≤ 2*n^2/r - n

theorem upper (F : GrowthMub.Frame v) (hi : Function.Injective (fun j => Y j - Z j)) :
    accurate m (table (n/m) (f X) (f Y) (f Z)) := by
  intro u hu
  rw [slice]
  let q := fun t => (n/m) * transition u (f X t)
  have ht := mix_trace q (f Y) (f Z) (fun t => F.unit _) (fun t => F.unit _)
  unfold q at ht
  rw [mass X u F hu,Complex.ofReal_pow,Complex.ofReal_natCast] at ht
  refine ⟨ht,?_⟩
  have hh : (mix q (f Y) (f Z)).trace = (Fintype.card (K×K):ℂ) := by
    rw [ht,Fintype.card_prod,Nat.cast_mul,sq]
  change ‖mix q (f Y) (f Z)-1‖^2 ≤ _
  rw [distance hh,Fintype.card_prod,Nat.cast_mul]
  unfold q
  linarith only [bound X Y Z u F hi hu]

#print axioms row
#print axioms bound
#print axioms upper
end
end GrowthOrbit
