import GrowthPulseLeak

/-! No lower bound at any individual match is needed if the ranks of
the matched weight matrices are included in the budget. -/
namespace GrowthPulse.Decoder
open Finset Matrix
noncomputable section

theorem scalar {I : Type} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, v i)^3 ≤ Fintype.card I * (∑ i, Real.sqrt (v i)*v i)^2 := by
  let z i := Real.sqrt (Real.sqrt (v i))
  have he (i) : z i ^ 2 = Real.sqrt (v i) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq univ z (fun i => z i * Real.sqrt (v i))
  have ha (i) : z i * (z i * Real.sqrt (v i)) = v i := by
    rw [← mul_assoc,← sq,he,← sq,Real.sq_sqrt (hv i)]
  simp only [ha,mul_pow,he,Real.sq_sqrt (hv _)] at hc
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => Real.sqrt (v i))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Real.sq_sqrt (hv _)] at hb
  by_cases hp : 0 < ∑ i, v i
  · have hh := pow_le_pow_left₀ (by positivity) hc 2
    rw [mul_pow] at hh
    have hu := hh.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    apply le_of_mul_le_mul_left _ hp
    convert hu using 1 <;> ring
  have hz : (∑ i, v i) = 0 := le_antisymm (not_lt.mp hp) (sum_nonneg fun i _ => hv i)
  rw [hz,zero_pow (by decide : 3 ≠ 0)]
  positivity

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
  (x y : H → H → G) (w : H → H → G → ℝ)
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card G:ℝ)
local notation "J" => H × H × H

def matched := ∑ i, ∑ k, ∑ j, w k i (x i j + y j k)
def budget := S * ∑ h, ((slice x y w h).rank:ℝ)

theorem mean {r : ℝ} (hr : 0 ≤ r) (ha : n^3*r ≤ matched x y w)
    (hw : ∀ k l g, 0 ≤ w k l g) (ht : ∀ k l, ∑ g, (w k l g)^2 ≤ 1) :
    n^7 * r^6 ≤ budget x y w * energy x y w := by
  have he := scalar (fun p : J => w p.2.1 p.1 (x p.1 p.2.2 + y p.2.2 p.2.1))
    (fun p => hw _ _ _)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul] at he
  have hh : (n^3*r)^3 ≤ n^3 * signal x y w ^2 := by
    refine (pow_le_pow_left₀ (by positivity) ha 3).trans ?_
    unfold matched signal
    rw [show n^3=n*(n*n) by ring]
    exact he
  have hv := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow (n^3) (signal x y w ^2),← pow_mul (signal x y w)] at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left (leakage x y w hw ht) (by positivity))
  unfold budget
  by_cases hn : Nonempty H
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n^11 by positivity)
    convert hu using 1 <;> ring
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp [energy]

/-- One positively weighted block must pay the full mean lower bound.
Each block may have its own finite group. -/
theorem mixture {A : Type} [Fintype A] (B : A → Type)
    [∀ a, Fintype (B a)] [∀ a, AddCommGroup (B a)]
    (X Y : ∀ a, H → H → B a) (W : ∀ a, H → H → B a → ℝ)
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (ha : n^3*r ≤ ∑ a, q a * matched (X a) (Y a) (W a))
    (hw : ∀ a k l g, 0 ≤ W a k l g)
    (ht : ∀ a k l, ∑ g, (W a k l g)^2 ≤ 1) :
    ∃ a, 0 < q a ∧ n^7*r^6 ≤ budget (X a) (Y a) (W a) * energy (X a) (Y a) (W a) := by
  by_contra! h
  have hp : ∃ a, 0 < q a := by
    by_contra! hh
    have hu := sum_nonpos (s:=univ) (fun a _ => hh a)
    linarith
  obtain ⟨b,hb⟩ := hp
  have hh (a) (hv : 0 < q a) : matched (X a) (Y a) (W a) < n^3*r := by
    by_contra! hn
    exact (h a hv).not_ge (mean _ _ _ hr hn (hw a) (ht a))
  have hu : (∑ a, q a * matched (X a) (Y a) (W a)) < ∑ a, q a * (n^3*r) := by
    apply sum_lt_sum
    · intro a _
      rcases (hq a).eq_or_lt with he|hv
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (hh a hv).le hv.le
    exact ⟨b,mem_univ _,mul_lt_mul_of_pos_left (hh b hb) hb⟩
  rw [← sum_mul,hs,one_mul] at hu
  exact ha.not_gt hu

#print axioms scalar
#print axioms mean
#print axioms mixture
end
end GrowthPulse.Decoder
