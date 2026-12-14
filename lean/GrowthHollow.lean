import GrowthHollowFlat

/-! A Frobenius-orthogonal split into two nilpotents, with no field
extension or ill-conditioned similarity, for a traceless dyadic diagonal. -/
namespace GrowthHollow
open Matrix GrowthExact GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ]


theorem split_zero (A : Matrix ι ι 𝕜) (ha : ∀ i, A i i = 0) :
    ∃ B C : Matrix ι ι 𝕜, B+C=A ∧ IsNilpotent B ∧ IsNilpotent C ∧
      ‖B‖^2 + ‖C‖^2 = ‖A‖^2 := by
  let d := fun i => (Fintype.equivFin ι i).val
  let B : Matrix ι ι 𝕜 := Matrix.of fun i j => if d j < d i then A i j else 0
  let C : Matrix ι ι 𝕜 := Matrix.of fun i j => if d j < d i then 0 else A i j
  refine ⟨B,C,?_,?_,?_,?_⟩
  · ext i j : 1
    by_cases h : d j < d i <;> simp [B,C,h]
  · apply GrowthDecompose.level_nil _ d
    exact fun i j h => ite_eq_right (not_lt.mpr h)
  · apply GrowthDecompose.level_nil _ (fun i => Fintype.card ι - d i)
    intro i j hij
    have hi : d i < Fintype.card ι := (Fintype.equivFin ι i).isLt
    have hj : d j < Fintype.card ι := (Fintype.equivFin ι j).isLt
    by_cases h : d j < d i
    · exact ite_eq_left h
    · have h' : i = j := (Fintype.equivFin ι).injective (Fin.ext (show d i = d j by omega))
      simp [C,h',ha]
  · rw [rowSquare,rowSquare,rowSquare,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : d j < d i <;> simp [B,C,h]

theorem conj_norm (H A : Matrix ι ι 𝕜) (h : H * Hᴴ = 1) :
    ‖H * A * Hᴴ‖^2 = ‖A‖^2 := by
  have ht : Hᴴ * H = 1 := mul_eq_one_comm.mp h
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← square_trace,← square_trace,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Hᴴ H,ht,Matrix.one_mul,
    ← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← Matrix.mul_assoc Hᴴ,ht,Matrix.one_mul]

theorem conj_nil (H A : Matrix ι ι 𝕜) (h : H * Hᴴ = 1) (ha : IsNilpotent A) :
    IsNilpotent (H * A * Hᴴ) := by
  have ht : Hᴴ * H = 1 := mul_eq_one_comm.mp h
  have hp (k : ℕ) : (H * A * Hᴴ)^k = H * A^k * Hᴴ := by
    induction k with
    | zero => simp [h]
    | succ k ih =>
      rw [pow_succ,ih,pow_succ,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc _ Hᴴ H,ht,Matrix.mul_one,Matrix.mul_assoc H]
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,by rw [hp,hk,Matrix.mul_zero,Matrix.zero_mul]⟩

theorem Flat.split (h : Flat 𝕜 ι) (d : ι → 𝕜) (hd : ∑ i, d i = 0) :
    ∃ B C : Matrix ι ι 𝕜, B+C=diagonal d ∧ IsNilpotent B ∧ IsNilpotent C ∧
      ‖B‖^2 + ‖C‖^2 = ‖diagonal d‖^2 := by
  obtain ⟨H,c,he,hc⟩ := h
  have ht : Hᴴ * H = 1 := mul_eq_one_comm.mp he
  have he' : Hᴴ * (Hᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,ht]
  have hh (i : ι) : (H * diagonal d * Hᴴ) i i = 0 := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ j, c * d j := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_diagonal,conjTranspose_apply,← hc i j]
        ring
      _ = 0 := by rw [← mul_sum,hd,mul_zero]
  obtain ⟨B,C,hs,hb,hc',hn⟩ := split_zero _ hh
  refine ⟨Hᴴ * B * (Hᴴ)ᴴ,Hᴴ * C * (Hᴴ)ᴴ,?_,conj_nil _ _ he' hb,conj_nil _ _ he' hc',?_⟩
  · rw [← Matrix.add_mul,← Matrix.mul_add,hs,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Hᴴ,← Matrix.mul_assoc Hᴴ,ht,Matrix.one_mul,
      Matrix.mul_assoc,ht,Matrix.mul_one]
  · rw [conj_norm _ _ he',conj_norm _ _ he',hn,conj_norm _ _ he]

end
end GrowthHollow
