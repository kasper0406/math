import GrowthOrbitRate

/-! All-wire accuracy and the near-maximal cost of an exact correction
at exactly the target product count. -/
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

local notation "I" => K × K × K
theorem critical (h : (2:K) ≠ 0) {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card K = k^12) :
    let T := Fin (k^3) × K × K
    Fintype.card T ^ 4 = Fintype.card K ^ 9 ∧
    ∃ x y z : T → K → ℂ,
    let U := table (n/(k:ℝ)^3) x y z
    (∑ t, growth (((n/(k:ℝ)^3:ℝ):ℂ) • leg (x t) (y t)) (leg (y t) (z t)) (leg (z t) (x t))) =
      n^3 ∧ U.trace = (Fintype.card K:ℂ)^3 ∧ U.rank ≤ Fintype.card T ∧
    n^6 ≤ Fintype.card T * (‖U-1‖^2 + n^3) ∧
    accurate ((k:ℝ)^3) U ∧ accurate ((k:ℝ)^3) (table (n/(k:ℝ)^3) y z x) ∧
    accurate ((k:ℝ)^3) (table (n/(k:ℝ)^3) z x y) ∧
    (∀ (W : Type) (A B C : W → Matrix K K ℂ) [Fintype W],
       U + ∑ i, term (A i) (B i) (C i) = 1 →
       2*n^3 * (1-105/(k:ℝ)^2) ≤ ∑ i, growth (A i) (B i) (C i)) ∧
    ∃ A B C : T ⊕ I → Matrix K K ℂ, U + ∑ i, term (A i) (B i) (C i) = 1 ∧
      (∑ i, growth (A i) (B i) (C i)) = 2*n^3 := by
  intro T
  have hc : Fintype.card T = k^3 * Fintype.card K^2 := by simp [T,sq]
  have hp : 0 < k^3 := pow_pos (by omega) _
  let _ : NeZero (k^3) := ⟨hp.ne'⟩
  have he : k^3 ≤ Fintype.card K := hn.symm ▸
    Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 3 ≤ 12)
  let s := (Fin.castLEEmb he).trans (Fintype.equivFin K).symm.toEmbedding
  obtain ⟨x,y,z,hw,ht,hr,hg,hx,hy,hz,hp',hu⟩ := frontier s s.injective h
  simp only [Fintype.card_fin,Nat.cast_pow] at hw ht hr hg hx hy hz hp' hu
  refine ⟨?_,x,y,z,hw,ht,hr.trans_eq hc.symm,?_,hx,hy,hz,?_,hu⟩
  · rw [hc,hn]
    ring
  · rw [hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact hg
  intro W A B C _ he'
  have ht' := hp' W A B C he'
  rw [hn,Nat.cast_pow] at ht' ⊢
  exact rate (k:=k) (by exact_mod_cast hk)
    (sum_nonneg fun _ _ => by unfold growth; positivity) ht'

#print axioms critical
end
end GrowthOrbit
