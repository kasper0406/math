import GrowthSeedTransform

/-! A coordinate cover and its clipped fractional-moment estimates.
All quantities in this file concern finite nonnegative arrays. -/
namespace GrowthSeed
open Finset
noncomputable section

variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]

structure Cover (c : A → ℝ) (X : A → I → ℝ) (Y : A → J → ℝ) (Z : A → K → ℝ) : Prop where
  hc : ∀ s, 0 ≤ c s
  hx : ∀ s i, 0 ≤ X s i
  hy : ∀ s j, 0 ≤ Y s j
  hz : ∀ s k, 0 ≤ Z s k
  covers : ∀ i j k, 1 ≤ ∑ s, c s * (X s i * (Y s j * Z s k))

variable {c : A → ℝ} {X : A → I → ℝ} {Y : A → J → ℝ} {Z : A → K → ℝ}

def vol (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :=
  (Fintype.card I : ℝ) * (Fintype.card J * (Fintype.card K:ℝ))

theorem clipped (f : A → ℝ) (hf : ∀ s, 0 ≤ f s) (h : 1 ≤ ∑ s, f s) :
    1 ≤ ∑ s, min 1 (f s) := by
  by_cases he : ∃ s, 1 ≤ f s
  · obtain ⟨s,hs⟩ := he
    have hu := single_le_sum (f := fun t => min 1 (f t))
      (fun t _ => le_min zero_le_one (hf t)) (mem_univ s)
    rwa [min_eq_left hs] at hu
  push Not at he
  simpa only [min_eq_right (he _).le] using h

theorem clip_pow {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    min 1 a ≤ a^p := by
  rcases le_total a 1 with h|h
  · rw [min_eq_right h]
    rcases ha.eq_or_lt with ha|ha
    · simp [← ha,Real.zero_rpow hp.ne']
    simpa using Real.rpow_le_rpow_of_exponent_ge ha h hp1
  · rw [min_eq_left h]
    exact Real.one_le_rpow h hp.le

theorem Cover.clip (h : Cover c X Y Z) :
    vol I J K ≤ ∑ s, ∑ u : I × J × K, min 1
      (c s * (X s u.1 * (Y s u.2.1 * Z s u.2.2))) := by
  rw [sum_comm]
  have hv : vol I J K = ∑ _ : I × J × K, (1:ℝ) := by simp [vol]
  rw [hv]
  exact sum_le_sum fun u _ => clipped _ (fun s => mul_nonneg (h.hc _)
    (mul_nonneg (h.hx _ _) (mul_nonneg (h.hy _ _) (h.hz _ _)))) (h.covers _ _ _)

def total (X : I → ℝ) (p : ℝ) := ∑ i, X i ^ p
def kept (X : I → ℝ) (S : Finset I) (p : ℝ) := ∑ i ∈ S, X i ^ p

omit [Fintype I] [Fintype J] [Fintype K] in
theorem parcel (x : I → ℝ) (y : J → ℝ) (z : K → ℝ) (c : ℝ)
    (P : Finset I) (Q : Finset J) (R : Finset K) (p : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hz : ∀ k, 0 ≤ z k) (hc : 0 ≤ c) :
    ∑ u ∈ P ×ˢ (Q ×ˢ R), (c * (x u.1 * (y u.2.1 * z u.2.2))) ^ p =
      c^p * (kept x P p * (kept y Q p * kept z R p)) := by
  simp only [sum_product,kept]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [Real.mul_rpow hc (mul_nonneg (hx i) (mul_nonneg (hy j) (hz k))),
    Real.mul_rpow (hx i) (mul_nonneg (hy j) (hz k)),Real.mul_rpow (hy j) (hz k)]

theorem Cover.residual (h : Cover c X Y Z) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (P : A → Finset I) (Q : A → Finset J) (R : A → Finset K) :
    vol I J K ≤ ∑ s,
      ((P s).card * ((Q s).card * ((R s).card:ℝ)) +
        c s ^ p * (total (X s) p * (total (Y s) p * total (Z s) p) -
        kept (X s) (P s) p * (kept (Y s) (Q s) p * kept (Z s) (R s) p))) := by
  classical
  apply h.clip.trans
  refine sum_le_sum fun s _ => ?_
  let B := P s ×ˢ (Q s ×ˢ R s)
  let f (u : I × J × K) := c s * (X s u.1 * (Y s u.2.1 * Z s u.2.2))
  have hs : ∑ u, min 1 (f u) ≤ ∑ u ∈ B, (1:ℝ) + ∑ u ∈ Bᶜ, (f u)^p := by
    rw [← sum_add_sum_compl B]
    refine add_le_add (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun u _ => ?_)
    exact clip_pow (mul_nonneg (h.hc _) (mul_nonneg (h.hx _ _)
      (mul_nonneg (h.hy _ _) (h.hz _ _)))) hp hp1
  have hc : ∑ u ∈ Bᶜ, (f u)^p = ∑ u, (f u)^p - ∑ u ∈ B, (f u)^p :=
    eq_sub_of_add_eq' (sum_add_sum_compl B (fun u => (f u)^p))
  rw [hc,sum_const,nsmul_eq_mul,mul_one] at hs
  have he := parcel (X s) (Y s) (Z s) (c s) univ univ univ p (h.hx s) (h.hy s) (h.hz s) (h.hc s)
  simp only [univ_product_univ] at he
  unfold B f at hs
  rw [he,parcel _ _ _ _ _ _ _ p (h.hx s) (h.hy s) (h.hz s) (h.hc s),← mul_sub,card_product,
    card_product,Nat.cast_mul,Nat.cast_mul] at hs
  exact hs

theorem Cover.moment (h : Cover c X Y Z) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    vol I J K ≤ ∑ s, c s ^ p * (total (X s) p * (total (Y s) p * total (Z s) p)) := by
  simpa [kept] using h.residual p hp hp1 (fun _ => ∅) (fun _ => ∅) (fun _ => ∅)

#print axioms Cover.residual
#print axioms Cover.moment
end
end GrowthSeed
