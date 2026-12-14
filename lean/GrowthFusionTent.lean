import GrowthFilterRanks

/-! Signed integer phase tests, with no bound on the number of frequencies. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section


theorem signed {N : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u N)
    (d : ℕ) (a : ℤ) (ha : d+a.natAbs ≤ N) (hn : N ≠ 0) :
    (∑ k ∈ range N, (weight d (u^k):ℂ)*(u^k)^a) = (N:ℂ) * (d-a.natAbs : ℕ) := by
  rcases a with m|m
  · simpa only [Int.ofNat_eq_natCast,zpow_natCast,Int.natAbs_natCast] using kernel hu d m ha
  change (∑ k ∈ range N, (weight d (u^k):ℂ)*(u^k)^(-((m+1:ℕ):ℤ))) = _
  have h := congrArg (starRingEnd ℂ) (kernel hu d (m+1) ha)
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_natCast] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro k _
  rw [zpow_neg,zpow_natCast,Complex.inv_eq_conj (by simp [norm_pow,hu.norm'_eq_one hn])]

variable {I : Type} [Fintype I]

def Harm (f : I → ℂ) (a : I → ℤ) (G : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖=1 → ‖∑ i, f i * z^(a i)‖ ≤ G

theorem Harm.shift {f : I → ℂ} {a : I → ℤ} {G : ℝ}
    (h : Harm f a G) (r : ℤ) :
    Harm f (fun i => a i - r) G := by
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
  simp only [zpow_sub₀ hn,← mul_div_assoc,← sum_div,norm_div,norm_zpow,hz,one_zpow,div_one]
  exact h z hz

theorem Harm.tent {f : I → ℂ} {a : I → ℤ} {G : ℝ}
    (h : Harm f a G) (d : ℕ) :
    ‖∑ i, f i * ((d - (a i).natAbs : ℕ) : ℂ)‖ ≤ d*G := by
  let N := d + ∑ i, (a i).natAbs + 1
  have hn : 0 < N := by unfold N; omega
  have hd : d ≤ N := by unfold N; omega
  have ha (i : I) : d+(a i).natAbs ≤ N := by
    have he : (a i).natAbs ≤ ∑ j, (a j).natAbs :=
      single_le_sum (f:=fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold N
    omega
  let u := Complex.exp (2 * Real.pi * Complex.I / N)
  have hu : IsPrimitiveRoot u N := Complex.isPrimitiveRoot_exp N hn.ne'
  have he : (N:ℂ) * (∑ i, f i * ((d-(a i).natAbs : ℕ) : ℂ)) =
      ∑ k ∈ range N, (weight d (u^k) : ℂ) * ∑ i, f i * (u^k)^(a i) := by
    simp only [mul_sum]
    rw [sum_comm (s:=range N)]
    exact sum_congr rfl fun i _ => by
      rw [mul_left_comm,← signed hu d (a i) (ha i) hn.ne',mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  rw [← Complex.norm_natCast N,← norm_mul,he,Complex.norm_natCast,← mul_assoc,← total hu d hd,
    sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have hw : 0 ≤ weight d (u^k) := sq_nonneg _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h _ (by simp [norm_pow,hu.norm'_eq_one hn.ne'])) hw

theorem Harm.band {f : I → ℂ} {a : I → ℤ} {G : ℝ}
    (h : Harm f a G) (r : ℤ) : ‖∑ i, if a i = r then f i else 0‖ ≤ G := by
  have ht := (h.shift r).tent 1
  have he (i : I) : f i * ((1-(a i-r).natAbs:ℕ):ℂ) = if a i=r then f i else 0 := by
    split
    · simp [*]
    · rw [show (1-(a i-r).natAbs:ℕ) = 0 by omega]
      simp
  simpa only [he,Nat.cast_one,one_mul] using ht

#print axioms Harm.tent
#print axioms Harm.band
end
end GrowthFusion.Filter
