import SmithReductionGood

/-! A valuation above p takes value one on integers prime to p. -/
namespace SmithGauge.Reduction
open Finset Matrix IsLocalRing
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

theorem int_le (v : Valuation L ℝ≥0) (a : ℤ) : v (a : L) ≤ 1 := by
  have hn (n : ℕ) : v (n : L) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (v.map_add _ _).trans (max_le ih (by simp))
  cases a with
  | ofNat a => simpa using hn a
  | negSucc a =>
    rw [show Int.negSucc a = -((a+1 : ℕ) : ℤ) by rfl, Int.cast_neg,v.map_neg,Int.cast_natCast]
    exact hn _

theorem prime_unit (v : Valuation L ℝ≥0) (a : ℤ) {p : ℕ} (hp : p.Prime)
    (hd : ¬p ∣ a.natAbs) (hv : v (p : L) < 1) : v (a : L) = 1 := by
  apply le_antisymm (int_le v a)
  by_contra! h
  have hc : IsCoprime (p : ℤ) a := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hd)
  obtain ⟨x,y,hxy⟩ := hc
  have he := congrArg (Int.castRingHom L) hxy
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at he
  have hu := v.map_add ((x : L)*p) ((y : L)*a)
  rw [he,map_one,map_mul,map_mul] at hu
  exact (not_lt_of_ge hu) (max_lt
    ((mul_le_of_le_one_left (bot_le) (int_le v x)).trans_lt hv)
    ((mul_le_of_le_one_left (bot_le) (int_le v y)).trans_lt h))

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem finite_inputs (s : Finset K) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, p.Prime → ¬p ∣ D →
      ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (ψ : K →+* L),
        v (p : L) < 1 → ∀ x ∈ s, v (ψ x) ≤ 1 := by
  let : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨a,ha,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨a.natAbs,Int.natAbs_pos.mpr ha,?_⟩
  intro p hp hd L hL v ψ hv x hx
  let ρ := (Int.castRingHom L).codRestrict v.valuationSubring (int_le v)
  have hc := integral_le v ψ ρ (fun z => by simp [ρ]) _ (h x hx)
  rwa [zsmul_eq_mul,map_mul,map_intCast,map_mul,prime_unit v a hp hd hv,one_mul] at hc

#print axioms finite_inputs

end
end SmithGauge.Reduction
