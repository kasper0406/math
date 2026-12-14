import GrowthSaturationBound

/-! Sharpness of the tuned product multiplier on explicit inputs.
The left-hand cap alone bounds the mass from above. -/
namespace GrowthSaturation
open Matrix GrowthTriple GrowthExact GrowthFilter Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "R" => (ι × ι) × ι
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
local notation "M" => Matrix ι ι ℂ
variable (S : Finset (ι × ι)) (r : ℝ)

local notation "J" => Finset.product S (univ : Finset ι)
local notation "g" => (fun t => growth (first t) (second t) (third S r t))
local notation "a" => (1 - (S.card:ℝ) / n^2)

def masses (c : ℝ) : Set ℝ :=
  {z | ∃ p : R → ℝ, (∑ t, p t) = z ∧ z ≤ 1 ∧
    (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ c * g t) ∧
    ∀ K : Finset R, n^2 * (∑ i ∈ K, p i) ≤ GrowthFraction.dim (flat first) K ∧
      n^2 * (∑ i ∈ K, p i) ≤ GrowthFraction.dim (flat second) K ∧
      n^2 * (∑ i ∈ K, p i) ≤ GrowthFraction.dim (flat (third S r)) K}

theorem ceiling (hn : 0 < n) (hr : 0 ≤ r) (c : ℝ) :
    ∀ z ∈ masses S r c, z ≤ 1 - a * (1 - c * r) := by
  rintro _ ⟨p,rfl,_,hp,hs⟩
  exact upper S r hn hr c p (fun t => (hp t).2) (hs J).1

theorem attained (hn : 0 < n) (hr : 0 ≤ r) {c : ℝ} (hc : 1 < c)
    (ht : c * (1+r) = 2) :
    IsGreatest (masses S r c) (1-rate c*(a*(1-r)^2)) := by
  have he : rate c * (1-r)^2 = 1 - c*r := by
    unfold rate
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linear_combination (c*r+c-2) * ht
  have hid : 1-rate c*(a*(1-r)^2) = 1 - a * (1-c*r) := by rw [← he]; ring
  have hh : 0 ≤ a := by
    rw [sub_nonneg,div_le_one (by positivity)]
    have hk := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ S)
    simpa [sq,Fintype.card_prod] using hk
  let ε := Real.sqrt (a*(1-r)^2)
  have he' : ε^2 = a*(1-r)^2 := Real.sq_sqrt (by positivity)
  have hb : ∑ p, ‖residual first second (third S r) p‖^2 ≤ n^3 * ε^2 :=
    le_of_eq (by rw [relative S r hn,he'])
  obtain ⟨p,hp,hu,hq,hs⟩ := tuned _ _ _ hn hc hb
  rw [he'] at hp
  have hm := upper S r hn hr c p (fun t => (hq t).2) (hs J).1
  refine ⟨?_,fun z hz => (ceiling S r hn hr c z hz).trans_eq hid.symm⟩
  have h := le_antisymm (hm.trans_eq hid.symm) hp
  exact ⟨p,h,h.symm.le.trans hu,hq,hs⟩

theorem doubled (hn : 0 < n) :
    IsGreatest (masses S 0 2) ((S.card:ℝ) / n^2) := by
  have h := attained S 0 hn le_rfl (by norm_num : (1:ℝ)<2) (by norm_num)
  simpa [show rate 2 = 1 by norm_num [rate]] using h

#print axioms ceiling
#print axioms attained
#print axioms doubled

end
end GrowthSaturation
