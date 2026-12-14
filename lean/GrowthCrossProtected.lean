import GrowthCrossExtension

/-! No single elementary flip can touch any of the four distinguished
terms, even though the extension does contain shared factors elsewhere. -/
namespace GrowthCross.Extension
open GrowthExact GrowthTurn Matrix Finset
noncomputable section

variable {ι τ : Type*} [DecidableEq ι] {δ : ℝ}

def focus (ι τ : Type*) (i : Fin 4) : Label ι τ := .inr (.inl (.inl i))

def Protected {J : Type*} (A : J → Matrix (K ι) (K ι) ℝ) (i : J) : Prop :=
  ∀ j (c : ℝ), c ≠ 0 → A i = c • A j → i = j

def stamp (W : Matrix (K ι) (K ι) ℝ) :=
  W (.inr 0) (.inr 0) * W (.inr 1) (.inr 1)

theorem stamp_single (a b : K ι) : stamp (Matrix.single a b 1) = 0 := by
  simp only [stamp, Matrix.single_apply,ite_mul,mul_ite,mul_zero,zero_mul,one_mul]
  split_ifs <;> first | rfl | grind

omit [DecidableEq ι] in
theorem push_protected (X : τ → Matrix ι ι ℝ) (Y : Example.I → Example.M)
    (Z : Edge ι → Matrix (K ι) (K ι) ℝ) (hy : Example.Simple Y)
    (hz : ∀ p, stamp (Z p) = 0) (i : Fin 4)
    (hi : Y (.inl i) 0 0 * Y (.inl i) 1 1 ≠ 0) :
    Protected (push X Y Z) (focus ι τ i) := by
  intro j c hc he
  have hw : stamp (push X Y Z (focus ι τ i)) = c^2 * stamp (push X Y Z j) := by
    rw [he]
    simp only [stamp,Matrix.smul_apply,smul_eq_mul]
    ring
  have h0 : stamp (push X Y Z (focus ι τ i)) ≠ 0 := hi
  rcases j with j|j|j
  · exfalso
    apply h0
    rw [hw]
    simp [stamp,push,left]
  · have hh (r s : Fin 2) := congrArg (fun U : Matrix (K ι) (K ι) ℝ =>
      U (.inr r) (.inr s)) he
    have hu : Y (.inl i) = c • Y j := by
      ext r s
      simpa [focus,push,right] using hh r s
    exact congrArg Sum.inr (congrArg Sum.inl (hy _ _ c hc hu))
  · exfalso
    apply h0
    rw [hw,show push X Y Z (.inr (.inr j)) = Z j from rfl,hz,mul_zero]

theorem protected_terms (A B C : τ → Matrix ι ι ℝ) (h : Example.Small δ) (i : Fin 4) :
    Protected (x A δ) (focus ι τ i) ∧ Protected (y B δ) (focus ι τ i) ∧
    Protected (z C δ) (focus ι τ i) := by
  obtain ⟨ha,hb,hc⟩ := Example.simple h
  obtain ⟨_,_,h₁,h₂⟩ := Example.node_bounds h i
  refine ⟨push_protected A _ ux ha (fun _ => stamp_single _ _) i ?_,
    push_protected B _ uy hb (fun _ => stamp_single _ _) i ?_,
    push_protected C _ uz hc (fun _ => stamp_single _ _) i ?_⟩
  · simp [Example.A,Example.D,Example.w_ne h,h₁]
  · simp [Example.B,Example.D,h₂]
  · simp [Example.C,Example.D,h₂]

omit [DecidableEq ι] in
theorem pair_large (h : Example.Small δ) :
    1 ≤ δ^2 * -crossing (Example.A δ) (Example.B δ) (Example.C δ) (.inl 0) (.inl 1) := by
  open Example in
    have he : crossing (A δ) (B δ) (C δ) (.inl 0) (.inl 1) =
        w δ 0 * w δ 1 * (q (node δ 0) * q (node δ 1) + 1) := by
      simp only [crossing,A,B,C,Sum.elim_inl,Matrix.mul_smul,Matrix.smul_mul,D_mul,
        trace_smul,smul_eq_mul,D_trace,RCLike.re_to_real,q]
      ring
  rw [he]
  open Example in
    rw [show δ^2 * -(w δ 0 * w δ 1 * (q (node δ 0) * q (node δ 1) + 1)) =
      δ * w δ 0 * (δ * -w δ 1) * (q (node δ 0) * q (node δ 1) + 1) by ring]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Example.w_zero_bound h).1 (Example.w_one_bound h).1)
    (le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos
      (Example.q_neg h).1.le (Example.q_neg h).2.le))

omit [DecidableEq ι] in
theorem retained [Fintype ι] [Fintype τ] [DecidableEq τ]
    (A B C : τ → Matrix (K ι) (K ι) ℝ) (h : Example.Small δ)
    (j : Fin 4 → τ) (hne : j 0 ≠ j 1)
    (hk : ∀ i, i = 0 ∨ i = 1 →
      term (A (j i)) (B (j i)) (C (j i)) =
      term (right ι (Example.A δ (.inl i))) (right ι (Example.B δ (.inl i)))
        (right ι (Example.C δ (.inl i)))) :
    1 ≤ δ^2 * cancellation A B C := by
  apply (pair_large h).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (pair_cost A B C hne)
  rw [← right_crossing (ι := ι) (Example.A δ) (Example.B δ) (Example.C δ)]
  rw [crossing,crossing,← pair_trace,← pair_trace,
    hk 0 (Or.inl rfl),hk 1 (Or.inr rfl)]
  exact le_rfl

#print axioms protected_terms
#print axioms retained
end
end GrowthCross.Extension
