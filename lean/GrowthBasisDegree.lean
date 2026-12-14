import GrowthBasisMask

/-! Bound the weighted mask size by the product of maximum row
and column degrees. -/
namespace GrowthBasis
open Matrix GrowthExact GrowthConditional GrowthRecord Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ
local notation "U" => unitaryGroup ι ℂ
local notation "N" => (Fintype.card ι : ℝ)^3
local notation "R" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "G" => (∑ t, g t)

def Degree (S : Finset (ι × ι)) (f : ι × ι → ι) (D : ℝ) :=
  ∀ i, ((S.filter (fun u => f u = i)).card:ℝ) ≤ D

theorem weighted_degree (S : Finset (ι × ι)) (f : ι × ι → ι) (D : ℝ) (hD : 0 ≤ D)
    (hd : Degree S f D) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ 1) :
    ∑ u ∈ S, a (f u) ≤ D := by
  have he : ∑ u ∈ S, a (f u) = ∑ i, ((S.filter (fun u => f u = i)).card:ℝ) * a i := by
    calc
      _ = ∑ u ∈ S, ∑ i, if f u = i then a i else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter,sum_const,nsmul_eq_mul]
  rw [he]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (ha i)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hD hs

omit [Fintype τ] in
theorem capacity_degree (t : τ) (S : Finset (ι × ι)) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hr : Degree S Prod.fst d) (hc : Degree S Prod.snd e) :
    capacity A B t S ^ 2 ≤ d*e := by
  have ha := sizes A t
  have hb := sizes B t
  have hh := sum_mul_sq_le_sq_mul_sq S (fun u => √(rowLaw A t u.1)) (fun u => √(colLaw B t u.2))
  simp only [sq_sqrt (ha.1 _),sq_sqrt (hb.2.1 _)] at hh
  exact hh.trans (mul_le_mul
    (weighted_degree S Prod.fst d hd hr _ ha.1 ha.2.2.1)
    (weighted_degree S Prod.snd e he hc _ hb.2.1 hb.2.2.2)
    (sum_nonneg fun _ _ => hb.2.1 _) hd)

#print axioms weighted_degree
#print axioms capacity_degree
end
end GrowthBasis
