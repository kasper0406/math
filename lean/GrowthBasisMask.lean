import GrowthBasisWeighted

/-! Mask coordinates are (i,k), matching the coordinates of the
conditional law. The entry of C is indexed by (k,i). -/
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

def room (t : τ) (u : ι × ι) := √(leftMass A u.1 t) * √(rightMass B u.2 t)
def capacity (t : τ) (S : Finset (ι × ι)) :=
  ∑ u ∈ S, √(rowLaw A t u.1) * √(colLaw B t u.2)
def tail (t : τ) (S : Finset (ι × ι)) :=
  √(∑ u ∈ Sᶜ, ‖C t u.2 u.1‖^2)
def outside (t : τ) (S : Finset (ι × ι)) :=
  ‖A t‖ * ‖B t‖ * tail C t S

omit [Fintype τ] in
theorem room_total (t : τ) :
    ∑ u, room A B t u ^ 2 = (‖A t‖ * ‖B t‖)^2 := by
  have ha (i) : 0 ≤ leftMass A i t := by unfold leftMass; positivity
  have hb (i) : 0 ≤ rightMass B i t := by unfold rightMass; positivity
  simp only [Fintype.sum_prod_type,room,mul_pow,sq_sqrt (ha _),sq_sqrt (hb _),
    ← Finset.mul_sum,← Finset.sum_mul,GrowthConditional.rows,GrowthConditional.cols]

omit [Fintype τ] in
theorem room_eq (t : τ) (S : Finset (ι × ι)) :
    ∑ u ∈ S, room A B t u = (‖A t‖ * ‖B t‖) * capacity A B t S := by
  by_cases ha : A t = 0
  · simp [room,leftMass,ha]
  by_cases hb : B t = 0
  · simp [room,rightMass,hb]
  have ha' := norm_ne_zero_iff.mpr ha
  have hb' := norm_ne_zero_iff.mpr hb
  rw [capacity,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hi : 0 ≤ leftMass A u.1 t := by unfold leftMass; positivity
  have hk : 0 ≤ rightMass B u.2 t := by unfold rightMass; positivity
  rw [room,rowLaw,colLaw,sqrt_div hi,sqrt_div hk,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]
  field_simp

variable {q : τ × ι × ι → ℝ} (h : Test A B C q)
include h

theorem on_mask (t : τ) (S : Finset (ι × ι)) :
    (∑ u ∈ S, N * q (t,u))^3 ≤ (g t)^2 * capacity A B t S ^ 2 := by
  have he := local_cube (fun u : S => N * q (t,u.val)) (fun u => room A B t u.val)
    (fun u => ‖C t u.val.2 u.val.1‖) (fun _ => by unfold room; positivity)
    (fun _ => norm_nonneg _) (fun _ => mul_nonneg h.positive.le (h.nonnegative _))
    (fun _ => h.capped _) (fun u => atom A B C h t u.val.1 u.val.2)
  change (∑ u ∈ S.attach, N * q (t,u.val))^3 ≤
    (∑ u ∈ S.attach, room A B t u.val)^2 * ∑ u ∈ S.attach, ‖C t u.val.2 u.val.1‖^2 at he
  rw [sum_attach S (fun u => N * q (t,u)),sum_attach S (room A B t),
    sum_attach S (fun u => ‖C t u.2 u.1‖^2),room_eq] at he
  have hu : ∑ u ∈ S, ‖C t u.2 u.1‖^2 ≤ ‖C t‖^2 := by
    refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) ?_
    rw [Fintype.sum_prod_type]
    exact (GrowthConditional.cols C t).le
  refine he.trans ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_)
  dsimp only [growth]
  ring

theorem off_mask (t : τ) (S : Finset (ι × ι)) :
    ∑ u ∈ Sᶜ, N * q (t,u) ≤ outside A B C t S := by
  let c (u : ι × ι) := ‖C t u.2 u.1‖
  have hu : ∑ u ∈ Sᶜ, N * q (t,u) ≤ ∑ u ∈ Sᶜ, room A B t u * c u :=
    sum_le_sum fun u _ => atom A B C h t u.1 u.2
  refine hu.trans ?_
  unfold outside tail
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (√_),sq_sqrt (by positivity)]
  have he := sum_mul_sq_le_sq_mul_sq Sᶜ (room A B t) c
  rw [← room_total]
  exact he.trans (mul_le_mul_of_nonneg_right
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

#print axioms on_mask
#print axioms off_mask
end
end GrowthBasis
