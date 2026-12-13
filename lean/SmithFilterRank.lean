import SmithFilter
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An unconditional mixed tensorization class. A tensor on two lists
of matched legs has a square flattening across the lists. If it is
invertible, all changes of bases preserve the uniform support test.
This property survives grouped products, including complete ties. -/
namespace SmithMixed.Rank
open Price Finset Matrix
noncomputable section

variable {K I W : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (g : W ≃ (∀ i, D i))

abbrev Axis (D : I → Type) (l : Bool × I) := D l.2

def onWords (N : ∀ i, Matrix (D i) (D i) K) : Matrix W W K :=
  Matrix.of fun x y => ∏ i, N i (g x i) (g y i)

omit [DecidableEq W] [∀ i, DecidableEq (D i)] in
theorem onWords_mul (N P : ∀ i, Matrix (D i) (D i) K) :
    onWords g (fun i => N i * P i) = onWords g N * onWords g P := by
  ext x y
  simp only [onWords,Matrix.of_apply,Matrix.mul_apply, Fintype.prod_sum,prod_mul_distrib]
  exact (Equiv.sum_comp g (fun z => (∏ i, N i (g x i) (z i)) *
    (∏ i, P i (z i) (g y i)))).symm

omit [DecidableEq I] [∀ i, Fintype (D i)] [Fintype W] in
theorem onWords_one : onWords g (fun i => (1 : Matrix (D i) (D i) K)) = 1 := by
  ext x y
  by_cases hx : x = y
  · subst y
    simp [onWords]
  rw [Matrix.one_apply_ne hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (g.injective.ne hx)
  exact prod_eq_zero (f := fun i => (1 : Matrix (D i) (D i) K) (g x i) (g y i))
    (mem_univ i) (Matrix.one_apply_ne hi)

theorem onWords_det {N : ∀ i, Matrix (D i) (D i) K} (h : ∀ i, (N i).det ≠ 0) :
    (onWords g N).det ≠ 0 := by
  apply det_ne_zero_of_left_inverse (B := onWords g (fun i => (N i)⁻¹))
  rw [← onWords_mul]
  simp only [fun i => Matrix.nonsing_inv_mul (N i) (isUnit_iff_ne_zero.mpr (h i)),
    onWords_one]

def joint (x y : W) (l : Bool × I) : Axis D l := if l.1 then g x l.2 else g y l.2

def table : Chart (W × W) (Axis D) where
  ix l x := joint g x.1 x.2 l
  c _ := 0

def entries (T : Matrix W W K) (x : W × W) := T x.1 x.2

variable (T : Matrix W W K) (M : ∀ l, Matrix (Axis D l) (Axis D l) K)
def transformed :=
  onWords g (fun i => M (true,i)) * T * (onWords g (fun i => M (false,i)))ᵀ

omit [DecidableEq W] [DecidableEq I] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem act_table (x y : W) :
    act (table g) (entries T) M (joint g x y) = transformed g T M x y := by
  simp only [act,table,joint,entries,Fintype.prod_prod_type,Fintype.prod_bool,
    Fintype.sum_prod_type,transformed,Matrix.mul_apply,Matrix.transpose_apply,onWords,
    Matrix.of_apply,Finset.sum_mul,Bool.false_eq_true,ite_true,ite_false]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def marginals (q : Law W) (l : Bool × I) : Law (Axis D l) :=
  q.map (fun x => g x l.2)

/-- A surviving determinant term is a perfect matching of rows to columns.
Use the uniform row law to obtain the prescribed marginals on every axis. -/
theorem carries (hT : T.det ≠ 0) (hM : ∀ l, (M l).det ≠ 0)
    (q : Law W) (hq : ∀ x y, q.w x = q.w y) :
    Carries (act (table g) (entries T) M) (marginals g q) := by
  have ht : (transformed g T M).det ≠ 0 := by
    rw [transformed,det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero (onWords_det g (fun i => hM (true,i))) hT)
      (onWords_det g (fun i => hM (false,i)))
  obtain ⟨σ,hn,hp⟩ := pivots (p := q) ⟨ht,fun i j _ => (hq i j).le⟩
  let f : W → ∀ l, Axis D l := fun x => joint g (σ x) x
  refine ⟨q.map f, fun l => ?_, fun x hx => ?_⟩
  · rw [Law.map_map]
    rcases l with ⟨b,i⟩
    cases b
    · rfl
    · change q.map (fun x => g (σ x) i) = q.map (fun x => g x i)
      rw [← Law.map_map q σ (fun x => g x i),law_perm q σ hp]
  · classical
    have hex : ∃ y, f y = x := by
      by_contra! h
      exact hx.ne' (by simp [Law.map,h])
    obtain ⟨y,rfl⟩ := hex
    exact (act_table g T M (σ y) y).symm ▸ hn y

variable {W' : Type} [Fintype W'] [DecidableEq W']
    {D' : I → Type} [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)]
    (g' : W' ≃ (∀ i, D' i))

def grouped : (W × W') ≃ (∀ i, D i × D' i) where
  toFun x i := (g x.1 i,g' x.2 i)
  invFun y := (g.symm (fun i => (y i).1),g'.symm (fun i => (y i).2))
  left_inv x := by simp
  right_inv y := by simp

omit [DecidableEq W] [DecidableEq W'] [DecidableEq I]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)] in
theorem act_grouped (S : Matrix W' W' K)
    (N : ∀ l, Matrix (Axis D l × Axis D' l) (Axis D l × Axis D' l) K) :
    act ((table g).prod (table g')) (fun x => entries T x.1 * entries S x.2) N =
      act (table (grouped g g')) (entries (Matrix.kronecker T S)) N := by
  funext x
  unfold act
  apply Fintype.sum_equiv (Equiv.prodProdProdComm W W W' W')
  intro y
  refine congrArg (fun z => entries T y.1 * entries S y.2 * z) ?_
  apply prod_congr rfl
  rintro ⟨b,i⟩ _
  cases b <;> rfl

def uniform (J : Type) [Fintype J] [Nonempty J] : Law J where
  w _ := (Fintype.card J : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hc : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]


omit [DecidableEq W] [Fintype I] in
theorem uniform_marginal [Nonempty W] [∀ i, Nonempty (D i)] (l : Bool × I) :
    marginals g (uniform W) l = uniform (Axis D l) := by
  let q := uniform W
  let p := marginals g q l
  have he (x y : D l.2) : p.w x = p.w y := by
    let σ : ∀ i, Equiv.Perm (D i) := fun i =>
      if h : i = l.2 then h.symm ▸ Equiv.swap x y else Equiv.refl _
    let τ := (g.trans (Equiv.piCongrRight σ)).trans g.symm
    change (q.map (fun z => g z l.2)).w x = (q.map (fun z => g z l.2)).w y
    unfold Law.map
    refine Fintype.sum_equiv τ _ _ fun z => ?_
    have ht : g (τ z) l.2 = Equiv.swap x y (g z l.2) := by simp [τ,σ]
    have hz : Equiv.swap x y (g z l.2) = y ↔ g z l.2 = x :=
      (Equiv.swap x y).injective.eq_iff' (Equiv.swap_apply_left x y)
    simp only [ht,hz,q,uniform]
  have hw (x : D l.2) : p.w x = (Fintype.card (D l.2) : ℝ)⁻¹ := by
    have ht := p.total
    simp only [fun y => he y x,sum_const,card_univ,nsmul_eq_mul] at ht
    exact eq_inv_of_mul_eq_one_right ht
  apply Law.ext_mean
  intro f
  refine sum_congr rfl fun x _ => ?_
  exact congrArg (· * f x) (hw x)

variable [Nonempty W] [Nonempty W'] [∀ i, Nonempty (D i)] [∀ i, Nonempty (D' i)]

/-- Each paired leg admits an arbitrary invertible matrix. No triangularity,
factorization, or separation of probability profiles is required. -/
theorem mixed_uniform (S : Matrix W' W' K) (hT : T.det ≠ 0) (hS : S.det ≠ 0)
    (N : ∀ l, Matrix (Axis D l × Axis D' l) (Axis D l × Axis D' l) K)
    (hN : ∀ l, (N l).det ≠ 0) :
    Carries (act ((table g).prod (table g')) (fun x => entries T x.1 * entries S x.2) N)
      (fun l => (uniform (Axis D l)).prod (uniform (Axis D' l))) := by
  have hd : (Matrix.kronecker T S).det ≠ 0 := by
    rw [Matrix.kronecker,Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hS)
  rw [act_grouped]
  have h := carries (grouped g g') _ N hd hN ((uniform W).prod (uniform W')) (fun _ _ => rfl)
  have he : marginals (grouped g g') ((uniform W).prod (uniform W')) =
      fun l => (uniform (Axis D l)).prod (uniform (Axis D' l)) := by
    funext l
    rw [← uniform_marginal g l,← uniform_marginal g' l]
    exact Law.map_prod (uniform W) (uniform W') (fun x => g x l.2) (fun x => g' x l.2)
  exact he ▸ h

/-- Dual entropy bound for arbitrary potentials on the paired coordinates. -/
theorem mixed_uniform_dual (S : Matrix W' W' K) (hT : T.det ≠ 0) (hS : S.det ≠ 0)
    (N : ∀ l, Matrix (Axis D l × Axis D' l) (Axis D l × Axis D' l) K)
    (hN : ∀ l, (N l).det ≠ 0) {a : Bool × I → ℝ} (ha : ∀ l, 0 < a l)
    (x : ∀ l, Axis D l × Axis D' l → ℝ) (b : ℝ)
    (hb : ∀ v, act ((table g).prod (table g')) (fun j => entries T j.1 * entries S j.2) N v ≠ 0 →
      ∑ l, x l (v l) ≤ b) :
    (∑ l, a l * (uniform (Axis D l)).H) + (∑ l, a l * (uniform (Axis D' l)).H) ≤
      b + Chart.penalty a x := by
  simpa only [Law.prod_H, mul_add, sum_add_distrib] using
    (mixed_uniform g T g' S hT hS N hN).dual ha x b hb

#print axioms onWords_det
#print axioms act_table
#print axioms carries
#print axioms act_grouped
#print axioms uniform_marginal
#print axioms mixed_uniform
#print axioms mixed_uniform_dual
end
end SmithMixed.Rank
