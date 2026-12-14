import GrowthGridRate

/-! Euclidean cost of shared products on the selected coordinates. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable {E T : Finset K} {ε : ℝ}
variable {G τ : Type*} [Fintype G] [Fintype τ] {u : G → K → K → K}
variable {I : Type*}

def len (s : Finset I) (f : I → K) := Real.sqrt (∑ j ∈ s, ‖f j‖^2)

theorem bilinear (s : Finset I) (f g : I → K) (hb : 0 ≤ b) (hg : ∀ j ∈ s, ‖g j‖ ≤ b) :
    ‖∑ j ∈ s, f j * g j‖ ≤ len s f * (Real.sqrt s.card * b) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (sum_le_sum (s:=s) (fun j hj => mul_le_mul_of_nonneg_left (hg j hj)
    (norm_nonneg (f j)))).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hb]
  rfl

def second (A : Finset K) (y : K → Fin A.card → K) :=
  Real.sqrt (∑ i ∈ A, len univ (y i)^2)

theorem right (A : Finset K) (y : K → Fin A.card → K) (hi : i ∈ A)
    {v : Fin A.card → K} (hv : ∀ j, ‖v j‖ ≤ 1) (r : ℕ) :
    ‖∑ j, y i j * (v j)^(r+1)‖ ≤ second A y * Real.sqrt A.card := by
  have hh (j) (_ : j ∈ (univ : Finset (Fin A.card))) : ‖(v j)^(r+1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hv j)
  refine (bilinear univ _ _ (by norm_num : (0:ℝ) ≤ 1) hh).trans ?_
  rw [card_univ,Fintype.card_fin,mul_one]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le
    (single_le_sum (f:=fun i => len univ (y i)^2) (fun _ _ => sq_nonneg _) hi))
    (Real.sqrt_nonneg _)

def third (A : Finset K) (c : G → K → K) :=
  Real.sqrt (∑ g, len A (c g)^2)

theorem read_cost (A : Finset K) (c : G → K → K) (hi : i ∈ A) :
    ∑ g, ‖c g i‖ ≤ Real.sqrt (Fintype.card G) * third A c := by
  have hh (g) : ‖c g i‖ ≤ 1 * len A (c g) := by
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (single_le_sum (f:=fun i => ‖c g i‖^2)
      (fun _ _ => sq_nonneg _) hi)
  refine (sum_le_sum (fun g _ => hh g)).trans ?_
  simpa [third] using (Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : G => (1:ℝ))
    (fun g => len A (c g)))

variable (A : Finset K) (x : τ → K → K) (y : τ → K → Fin A.card → K)
    (c : τ → G → K → K)

def price := ∑ t, len A (x t) * second A (y t) * third A (c t)

def part (g : G) (i : K) :=
  (A.card:ℝ) * ∑ t, len A (x t) * second A (y t) * ‖c t g i‖

theorem parts (hi : i ∈ A) :
    ∑ g, part A x y c g i ≤ (A.card:ℝ) * (Real.sqrt (Fintype.card G) * price A x y c) := by
  unfold part price
  rw [← Finset.mul_sum,sum_comm,Finset.mul_sum (a:=Real.sqrt (Fintype.card G))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (read_cost A (c t) hi)
    (by unfold len second; positivity)).trans_eq ?_
  ring

#print axioms bilinear
#print axioms right
#print axioms read_cost
#print axioms parts
end
end GrowthGrid
