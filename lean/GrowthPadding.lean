import GrowthDualMap

/-! Opposite copies preserve exact multiplication and can amplify a single
exceptional coordinate without changing the product count exponent. -/
namespace GrowthDual.Padding
open Matrix GrowthSpectral Finset GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

def copies (τ : Type*) [DecidableEq τ] : Matrix (Bool × τ) τ ℝ :=
  Matrix.of fun i j => if i.2 = j then (if i.1 then 1 else -1) else 0

omit [DecidableEq ι] in
theorem copy_apply {I : Type*} (X : Matrix τ I ℝ) (i : Bool × τ) (j : I) :
    (copies τ * X) i j = (if i.1 then 1 else -1) * X i.2 j := by
  simp [copies, Matrix.mul_apply,ite_mul]

theorem copy_gram : (copies τ)ᴴ * copies τ = (2:ℝ) • (1 : Matrix τ τ ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, copies, Fintype.sum_prod_type]
    norm_num
  · simp [Matrix.mul_apply, copies, Fintype.sum_prod_type,h,Ne.symm h]

omit [DecidableEq ι] in
theorem transport (X : Matrix ι τ ℝ) (T : Matrix ι Unit ℝ) (s : ℝ) :
    let Y := X * (copies τ)ᴴ
    small Y (2*s) * (Yᴴ*T) = copies τ * (small X s * (Xᴴ*T)) := by
  let E := copies τ
  let Y := X * Eᴴ
  have hh : Yᴴ*Y*E = (2:ℝ) • (E * (Xᴴ*X)) := by
    unfold Y E
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc X,copy_gram,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul]
  have hl := low_intertwine (posSemidef_conjTranspose_mul_self Y)
    (posSemidef_conjTranspose_mul_self X) E 2 s (by norm_num) hh
  change small Y (2*s)*E = E * small X s at hl
  change small Y (2*s) * (Yᴴ*T) = E * _
  have hy : Yᴴ = E*Xᴴ := by unfold Y; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hy,Matrix.mul_assoc E Xᴴ,← Matrix.mul_assoc,hl,Matrix.mul_assoc]

def amount (w : τ → ℝ) (j : τ) (u M : ℝ) (t : τ) :=
  u + if t = j then M / w j else 0

def first (A : τ → Matrix ι ι ℝ) (a : τ → ℝ) (t : Bool × τ) :=
  (if t.1 then 1 + a t.2 else -a t.2) • A t.2

def rest (A : τ → Matrix ι ι ℝ) (t : Bool × τ) := A t.2

variable (A B C : τ → Matrix ι ι ℝ) (a : τ → ℝ)

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
theorem scaled (t : τ) (r : ℝ) :
    term (r • A t) (B t) (C t) = r • term (A t) (B t) (C t) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  rw [term_apply,Matrix.smul_apply,Matrix.smul_apply,term_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

omit [Fintype ι] [DecidableEq τ] in
theorem exact_pad (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, term (first A a t) (rest B t) (rest C t) = 1 := by
  rw [← hid,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [first,rest,Bool.false_eq_true,ite_true,ite_false,scaled,← add_smul]
  simp

omit [Fintype τ] [DecidableEq τ] in
theorem growth_scale (t : τ) (r : ℝ) :
    growth (r • A t) (B t) (C t) = |r| * growth (A t) (B t) (C t) := by
  simp only [growth,norm_smul,Real.norm_eq_abs,mul_assoc]

omit [Fintype τ] [DecidableEq τ] in
theorem norm_scale (t : τ) (r : ℝ) (hr : 0 < r) :
    atom (r • A t) (B t) (C t) = atom (A t) (B t) (C t) ∧
    atom ((-r) • A t) (B t) (C t) = -atom (A t) (B t) (C t) := by
  unfold atom
  rw [growth_scale,growth_scale,scaled,scaled,abs_neg,abs_of_pos hr]
  simp only [RCLike.ofReal_real_eq_id,id_eq, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne',mul_one,neg_smul,smul_neg, and_self]

theorem dict (ha : ∀ t, 0 < a t) :
    dictionary (first A a) (rest B) (rest C) = dictionary A B C * (copies τ)ᴴ := by
  ext z ⟨b,t⟩
  simp only [dictionary,Matrix.mul_apply,conjTranspose_apply,copies,Matrix.of_apply,star_trivial,
    mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true,first,rest]
  cases b
  · simp only [Bool.false_eq_true,ite_false,(norm_scale A B C t _ (ha t)).2,Matrix.neg_apply,mul_neg_one]
  · simp [(norm_scale A B C t _ (add_pos zero_lt_one (ha t))).1]

theorem filter (ha : ∀ t, 0 < a t) (s : ℝ) :
    filtered (first A a) (rest B) (rest C) (2*s) = copies τ * filtered A B C s := by
  simp only [filtered,response,dict A B C a ha]
  exact transport (dictionary A B C) (target ι ℝ) s

omit [DecidableEq τ] in
theorem total (ha : ∀ t, 0 < a t) :
    ∑ t, weights (first A a) (rest B) (rest C) t =
      ∑ t, (1+2*a t)*weights A B C t := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [weights,first,rest,Bool.false_eq_true,ite_true,ite_false,growth_scale,
    abs_neg,abs_of_pos (ha t),abs_of_pos (add_pos zero_lt_one (ha t))]
  ring

theorem amplify (hid : ∑ t, term (A t) (B t) (C t) = 1) (j : τ)
    (hj : 0 < weights A B C j) (u M : ℝ) (hu : 0 < u) (hm : 0 ≤ M) :
    let a := amount (weights A B C) j u M
    let D := first A a
    let F := rest B
    let H := rest C
    (∑ t, term (D t) (F t) (H t) = 1) ∧
    (∑ t, weights D F H t = (1 + 2*u)*(∑ t, weights A B C t) + 2*M) ∧
    ∀ s m : ℝ, M * (filtered A B C s j () - m) ≤
      ∑ t, weights D F H t * max (RCLike.re (filtered D F H (2*s) t ()) - m) 0 := by
  let a := amount (weights A B C) j u M
  have ha (t : τ) : 0 < a t := by
    unfold a amount
    split
    · exact add_pos_of_pos_of_nonneg hu (div_nonneg hm hj.le)
    · simpa using hu
  refine ⟨exact_pad A B C a hid,?_,?_⟩
  · rw [total A B C a ha,Finset.mul_sum]
    have aux (t : τ) : (1 + 2*a t)*weights A B C t =
        (1+2*u)*weights A B C t + if t = j then 2*M else 0 := by
      by_cases h : t = j
      · subst t
        simp only [a,amount,ite_true]
        field_simp
        ring
      · simp [a,amount,h]
    simp only [aux,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  · intro s m
    rw [filter A B C a ha]
    refine le_trans ?_ (single_le_sum (f := fun t => weights (first A a) (rest B) (rest C) t *
      max (RCLike.re ((copies τ * filtered A B C s) t ()) - m) 0)
      (fun t _ => mul_nonneg (weights_nonneg _ _ _ t) (le_max_right _ _)) (mem_univ (true,j)))
    have hw : M ≤ weights (first A a) (rest B) (rest C) (true,j) := by
      simp only [weights,first,rest,ite_true,growth_scale,abs_of_pos (add_pos zero_lt_one (ha j))]
      change M ≤ (1+a j)*weights A B C j
      simp only [a,amount,ite_true,add_mul,div_mul_cancel₀ M hj.ne',one_mul]
      linarith only [hj,mul_pos hu hj]
    simp only [copy_apply,ite_true,one_mul,RCLike.re_to_real]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hm).trans
      (mul_le_mul_of_nonneg_right hw (le_max_right _ _))

/-- A single coordinate at least one half can invalidate the N/4 weighted
criterion at every L ≥ 4, with fixed overhead in growth and count. -/
theorem defeats_tail (hid : ∑ t, term (A t) (B t) (C t) = 1) (j : τ)
    (hj : 0 < weights A B C j) (u N s : ℝ) (hu : 0 < u) (hn : 0 < N)
    (hs : 1/2 ≤ filtered A B C s j ()) :
    ∃ D F H : Bool × τ → Matrix ι ι ℝ,
      (∑ t, term (D t) (F t) (H t) = 1) ∧
      (∑ t, weights D F H t = (1+2*u)*(∑ t, weights A B C t) + 4*N) ∧
      ∀ L : ℝ, 4 ≤ L → N/4 <
        ∑ t, weights D F H t * max (RCLike.re (filtered D F H (2*s) t ()) - 1/L) 0 := by
  obtain ⟨h1,h2,h3⟩ := amplify A B C hid j hj u (2*N) hu (by positivity)
  refine ⟨_,_,_,h1,h2.trans (by ring),?_⟩
  intro L hL
  refine lt_of_lt_of_le ?_ (h3 s (1/L))
  have hl : 1/L ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hL
  linarith only [hn,mul_le_mul_of_nonneg_left hs hn.le,mul_le_mul_of_nonneg_left hl hn.le]

end
end GrowthDual.Padding
