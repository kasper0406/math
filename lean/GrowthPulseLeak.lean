import GrowthPulseDecoder

/-! A common floor for the magnitudes received by all required products
forces a large amount of unwanted squared coefficient mass. -/
namespace GrowthPulse.Decoder
open Finset Matrix
noncomputable section

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
    (x y : H → H → G) (w : H → H → G → ℝ)
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card G:ℝ)
local notation "J" => H × H × H

variable [DecidableEq H]

def unwanted :=
  ∑ u : J, ∑ v : J, if u=v then 0 else
    w u.2.1 v.1 (x u.1 u.2.2 + y v.2.2 v.2.1)^2

omit [Fintype G] in
theorem clip {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i j k, r ≤ w k i (x i j + y j k)) :
    energy x y (fun k i g => min r (w k i g)) ≤ n^3*r^2 + unwanted x y w := by
  let f (u v : J) := w u.2.1 v.1 (x u.1 u.2.2 + y v.2.2 v.2.1)
  have he (u v : J) : (min r (f u v))^2 ≤
      (if u=v then r^2 else 0) + if u=v then 0 else (f u v)^2 := by
    by_cases h : u=v
    · subst v
      simp only [ite_true,add_zero]
      exact le_of_eq (by unfold f; rw [min_eq_left (ha _ _ _)])
    simp only [h,ite_false,zero_add]
    rcases le_total r (f u v) with hh|hh
    · rw [min_eq_left hh]
      exact pow_le_pow_left₀ hr hh 2
    rw [min_eq_right hh]
  have hb := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ => he u v
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul] at hb
  exact hb.trans_eq (by unfold unwanted; dsimp only [f]; ring)

omit [Fintype G] [DecidableEq H] in
theorem constant_rank {r : ℝ} (ha : ∀ i j k, r ≤ w k i (x i j + y j k)) (h : H) :
    (slice x y (fun k i g => min r (w k i g)) h).rank ≤ 1 := by
  have he : slice x y (fun k i g => min r (w k i g)) h =
      vecMulVec (fun _ : H => (r:ℂ)) (fun _ : H => 1) := by
    ext k i
    simp [slice,vecMulVec,min_eq_left (ha i h k)]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem floor {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i j k, r ≤ w k i (x i j + y j k))
    (hw : ∀ k l g, 0 ≤ w k l g) (ht : ∀ k l, ∑ g, (w k l g)^2 ≤ 1) :
    n^6*r^6 ≤ S * (n^3*r^2 + unwanted x y w) := by
  let f k l g := min r (w k l g)
  have hf (k l g) : 0 ≤ f k l g := le_min hr (hw k l g)
  have he (k l) : ∑ g, (f k l g)^2 ≤ 1 :=
    (sum_le_sum fun g _ => pow_le_pow_left₀ (hf k l g) (min_le_right r (w k l g)) 2).trans
      (ht k l)
  have hh : ∑ h, ((slice x y f h).rank:ℝ) ≤ n := by
    have hu := sum_le_sum (s:=univ) fun h _ => constant_rank x y w ha h
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hu
    exact_mod_cast hu
  have hu : 0 ≤ energy x y f := by unfold energy; positivity
  have hb := (leakage x y f hf he).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (by positivity)) (clip x y w hr ha) hu (by positivity))
  have hs : signal x y f ^4 = n^12*r^6 := by
    have hv (i j k : H) : f k i (x i j + y j k) = r := min_eq_left (ha i j k)
    simp only [signal,hv,sum_const,card_univ,nsmul_eq_mul,mul_pow]
    rw [show Real.sqrt r ^ 4 = r^2 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt hr]]
    ring
  rw [hs] at hb
  by_cases hn : Nonempty H
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n^6 by positivity)
    convert hb using 1 <;> ring
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp [unwanted]

#print axioms floor
end
end GrowthPulse.Decoder
