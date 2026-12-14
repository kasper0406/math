import GrowthCross
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Replace a product by an interpolating family without changing any
coefficient. The Vandermonde test below certifies that the replacement
and the untouched products are independent together. -/
namespace GrowthCross
open GrowthExact Matrix Finset Polynomial
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ ρ : Type*} [Fintype τ] [DecidableEq τ]

/-- Lagrange coefficient for evaluating at zero. -/
def lag (t : τ → 𝕜) (i : τ) : 𝕜 := ∏ j ∈ univ.erase i, t j / (t j - t i)

theorem lag_eval (t : τ → 𝕜) (i : τ) :
    (Lagrange.basis univ t i).eval 0 = lag t i := by
  rw [lag,Lagrange.basis,eval_prod]
  apply prod_congr rfl
  intro j _
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,zero_sub]
  rw [← neg_sub (t j),inv_neg,neg_mul_neg,div_eq_mul_inv,mul_comm]

theorem lag_ne {t : τ → 𝕜} (hi : Function.Injective t) (hn : ∀ i, t i ≠ 0) (i : τ) :
    lag t i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => div_ne_zero (hn j) ?_
  exact sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1)

theorem interpolate_zero {t : τ → 𝕜} (hi : Function.Injective t) (p : 𝕜[X])
    (hp : p.natDegree < Fintype.card τ) :
    ∑ i, lag t i * p.eval (t i) = p.eval 0 := by
  have hd : p.degree < ↑(univ : Finset τ).card := by
    rw [card_univ,Nat.cast_withBot]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  have he := congrArg (Polynomial.eval (0:𝕜)) (Lagrange.eq_interpolate hi.injOn hd)
  rw [he,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,lag_eval,mul_comm]

abbrev Path (ι 𝕜 : Type*) [RCLike 𝕜] := Matrix ι ι 𝕜[X]

def sample (P : Path ι 𝕜) (x : 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => (P i j).eval x

def degrees (P : Path ι 𝕜) (b : ℕ) : Prop := ∀ i j, (P i j).natDegree ≤ b

variable {P Q R : Path ι 𝕜} {b : ℕ} {t : τ → 𝕜}

omit [Fintype τ] [DecidableEq τ] in
theorem triple_degree (hP : degrees P b) (hQ : degrees Q b) (hR : degrees R b)
    (i j k l m n : ι) :
    (P i m * (Q j n * R k l)).natDegree ≤ 3*b := by
  have h := (natDegree_mul_le (p := P i m) (q := Q j n * R k l)).trans
    (Nat.add_le_add (hP _ _) (natDegree_mul_le.trans (Nat.add_le_add (hQ _ _) (hR _ _))))
  omega

theorem interpolate_term (hi : Function.Injective t) (hn : 3*b < Fintype.card τ)
    (hP : degrees P b) (hQ : degrees Q b) (hR : degrees R b) :
    ∑ i, term (lag t i • sample P (t i)) (sample Q (t i)) (sample R (t i)) =
      term (sample P 0) (sample Q 0) (sample R 0) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  have he := interpolate_zero hi _ ((triple_degree hP hQ hR i j k l m n).trans_lt hn)
  simpa only [Matrix.sum_apply,term_apply,sample,Matrix.smul_apply,Matrix.of_apply,
    smul_eq_mul,eval_mul,mul_assoc] using he

variable (A B C : ρ → Matrix ι ι 𝕜)

theorem replacement [Fintype ρ] [DecidableEq ι] (hi : Function.Injective t)
    (hn : 3*b < Fintype.card τ) (hP : degrees P b) (hQ : degrees Q b) (hR : degrees R b)
    (hid : term (sample P 0) (sample Q 0) (sample R 0) + ∑ j, term (A j) (B j) (C j) = 1) :
    ∑ i : τ ⊕ ρ, term
      (Sum.elim (fun j => lag t j • sample P (t j)) A i)
      (Sum.elim (fun j => sample Q (t j)) B i)
      (Sum.elim (fun j => sample R (t j)) C i) = 1 := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    interpolate_term hi hn hP hQ hR,hid]

/-- A vanishing list of moments forces all coefficients to vanish. -/
theorem moments (hi : Function.Injective t) (w : τ → 𝕜)
    (hw : ∀ k : Fin (Fintype.card τ), ∑ j, w j * t j ^ (k : ℕ) = 0) :
    ∀ i, w i = 0 := by
  intro i
  let p := Lagrange.basis univ t i
  have hd : p.natDegree < Fintype.card τ := by
    rw [show p = _ from rfl, Lagrange.natDegree_basis hi.injOn (mem_univ i), card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) (by decide)
  have ht : ∑ j, w j * p.eval (t j) = w i := by
    rw [sum_eq_single i]
    · rw [show p = _ from rfl,Lagrange.eval_basis_self hi.injOn (mem_univ i),mul_one]
    · intro j _ hj
      rw [show p = _ from rfl,Lagrange.eval_basis_of_ne hj.symm (mem_univ j),mul_zero]
    · simp
  rw [← ht]
  simp_rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have he := congrArg (fun z => p.coeff k.val * z) (hw k)
  simp only [Finset.mul_sum,mul_zero] at he
  simpa only [mul_left_comm,mul_comm,mul_assoc] using he

/-- Coefficient at degree k of the product tensor along a polynomial path. -/
def coeffOp (P Q R : Path ι 𝕜) (k : ℕ) :
    Matrix (ι × ι × ι) (ι × ι × ι) 𝕜 :=
  Matrix.of fun i j => (P i.1 j.2.1 * (Q i.2.1 j.2.2 * R i.2.2 j.1)).coeff k

omit [Fintype τ] [DecidableEq τ] in
theorem expand {m : ℕ} (hm : 3*b < m) (hP : degrees P b) (hQ : degrees Q b)
    (hR : degrees R b) (x : 𝕜) :
    term (sample P x) (sample Q x) (sample R x) =
      ∑ k : Fin m, x ^ (k : ℕ) • coeffOp P Q R k.val := by
  ext ⟨i,j,k⟩ ⟨l,u,n⟩ : 1
  have he := eval_eq_sum_range' ((triple_degree hP hQ hR i j k l u n).trans_lt hm) x
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [Matrix.sum_apply,term_apply,sample,coeffOp,Matrix.smul_apply,Matrix.of_apply,
    smul_eq_mul,eval_mul,mul_comm] using he

/-- Independence in the ambient space, including any untouched family. -/
theorem independent [Fintype ρ] (hi : Function.Injective t) (hz : ∀ i, t i ≠ 0)
    (hn : 3*b < Fintype.card τ) (hP : degrees P b) (hQ : degrees Q b) (hR : degrees R b)
    (hl : LinearIndependent 𝕜 (Sum.elim (fun k : Fin (Fintype.card τ) => coeffOp P Q R k.val)
      (fun j => term (A j) (B j) (C j)))) :
    LinearIndependent 𝕜 (fun i : τ ⊕ ρ => term
      (Sum.elim (fun j => lag t j • sample P (t j)) A i)
      (Sum.elim (fun j => sample Q (t j)) B i)
      (Sum.elim (fun j => sample R (t j)) C i)) := by
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g hg
  let c (k : Fin (Fintype.card τ)) :=
    ∑ i, (g (.inl i) * lag t i) * (t i) ^ (k : ℕ)
  have he (j) : term (lag t j • sample P (t j)) (sample Q (t j)) (sample R (t j)) =
      lag t j • term (sample P (t j)) (sample Q (t j)) (sample R (t j)) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    simp only [term_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hw := hl (Sum.elim c (fun j => g (.inr j))) (by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,he,expand hn hP hQ hR,
      c,Finset.smul_sum,smul_smul,Finset.sum_smul] at hg ⊢
    rw [sum_comm] at hg
    simpa only [mul_assoc] using hg)
  rintro (i|j)
  · have hm := moments hi (fun i => g (.inl i) * lag t i) (fun k => hw (.inl k))
    exact (mul_eq_zero.mp (hm i)).resolve_right (lag_ne hi hz i)
  · exact hw (.inr j)

#print axioms replacement
#print axioms independent
end
end GrowthCross
