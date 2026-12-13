import SmithFlagLimit
import SmithFlagProduct

/-! Rational frequencies as integral multiplicities with a common denominator. -/
namespace SmithMixed.Flag
open Price Finset
noncomputable section

variable {L : Type} [Fintype L] {A : L → Type} [∀ l, Fintype (A l)]

theorem denominator (p : ∀ l, Law (A l)) (h : Rational p) (hp : ∀ l i, 0 < (p l).w i) :
    ∃ (D : ℕ) (m : ∀ l, A l → ℕ), 0 < D ∧ (∀ l i, 0 < m l i) ∧
      (∀ l i, (m l i : ℝ) = D * (p l).w i) ∧ (∀ l, ∑ i, m l i = D) ∧
      (∀ l i j, m l i = m l j ↔ (p l).w i = (p l).w j) := by
  classical
  choose r hr using h
  let d : Sigma A → ℕ := fun x => (r x.1 x.2).den
  let D := ∏ x, d x
  have hd : 0 < D := prod_pos (fun i _ => Rat.den_pos _)
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hex (l : L) (i : A l) : ∃ n : ℕ, (n : ℝ) = D * (p l).w i := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem d (mem_univ ⟨l,i⟩)
    let z := (k:ℤ) * (r l i).num
    have hz : (z:ℝ) = D * (p l).w i := by
      change D = (r l i).den * k at hk
      rw [hr,hk,Nat.cast_mul,mul_comm _ (k : ℝ),mul_assoc]
      have he := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num (r l i))
      simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at he
      simp only [z,Int.cast_mul,Int.cast_natCast,he]
    have hn : (0:ℝ) < z := hz.symm ▸ mul_pos hd' (hp l i)
    exact ⟨z.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hn.le),hz]⟩
  choose m hm using hex
  refine ⟨D,m,hd,fun l i => ?_,hm,fun l => ?_,fun l i j => ?_⟩
  · have hn : 0 < (m l i:ℝ) := (hm l i).symm ▸ mul_pos hd' (hp l i)
    exact_mod_cast hn
  · have hh : (∑ i, (m l i : ℝ)) = D := by
      simp only [hm,← mul_sum,(p l).total,mul_one]
    exact_mod_cast hh
  · rw [← Nat.cast_inj (R := ℝ),hm,hm,mul_right_inj' hd'.ne']

#print axioms denominator
end
end SmithMixed.Flag
