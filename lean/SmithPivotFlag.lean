import SmithPivot
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Tuple.Basic

/-! Simultaneous ordered flags by maximum-weight Gaussian elimination
over an arbitrary field. Ties are allowed in either family of scores. -/
namespace SmithPivotFlag
open Matrix Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private def prepend (r : Fin (n+1)) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective
    (Fin.cons (α:=fun _ => Fin (n+1)) r fun j => r.succAbove (p j))
    (Finite.injective_iff_bijective.mp (by
      intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun _ => rfl
      · rename_i j
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact fun h => (r.succAbove_ne (p j) h.symm).elim
      · rename_i i
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact fun h => (r.succAbove_ne (p i) h).elim
      · simp))

@[simp] private theorem prepend_zero (r : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    prepend r p 0 = r := rfl

@[simp] private theorem prepend_succ (r : Fin (n+1)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    prepend r p i.succ = r.succAbove (p i) := by
  simp [prepend]

private def extend (r : Fin (n+1)) (x : Fin (n+1) → K)
    (U : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i => Fin.cons (α:=fun _ => K) (x i)
    (fun j => Fin.insertNth (α:=fun _ => K) r 0 (fun k => U k j) i)

variable (r c : Fin (n+1)) (x : Fin (n+1) → K) (U V : Matrix (Fin n) (Fin n) K)

@[simp] private theorem extend_zero (i : Fin (n+1)) : extend r x U i 0 = x i := rfl

@[simp] private theorem extend_pivot (j : Fin n) : extend r x U r j.succ = 0 := by
  simp [extend]

@[simp] private theorem extend_side (i j : Fin n) :
    extend r x U (r.succAbove i) j.succ = U i j := by simp [extend]

def Lower (p : Equiv.Perm (Fin n)) : Prop := ∀ i j, i < j → U (p i) j = 0

def Supported (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) : Prop :=
  ∀ i j, U i j ≠ 0 → a i ≤ a (p j)

private theorem lower_extend (p : Equiv.Perm (Fin n)) (h : Lower U p) :
    Lower (extend r x U) (prepend r p) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ j =>
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa only [prepend_succ,extend_side] using h i j (Fin.succ_lt_succ_iff.mp hij)

private theorem support_extend (p : Equiv.Perm (Fin n)) (a : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ≠ 0 → a i ≤ a r) (h : Supported U p (a ∘ r.succAbove)) :
    Supported (extend r x U) (prepend r p) a := by
  intro i j
  induction j using Fin.cases with
  | zero => simpa using hx i
  | succ j =>
    induction i using Fin.succAboveCases r
    · simp
    · rename_i i
      simpa using h i j

private def schur (M : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => M (r.succAbove i) (c.succAbove j) -
    M (r.succAbove i) c * (M r (c.succAbove j) / M r c)

private theorem factor (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : M r c ≠ 0) (he : schur r c M = U * Vᵀ) :
    M = extend r (fun i => M i c) U * (extend c (fun j => M r j / M r c) V)ᵀ := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  induction i using Fin.succAboveCases r
  · simp [mul_div_cancel₀ _ h]
  · rename_i i
    induction j using Fin.succAboveCases c
    · simp [div_self h]
    · rename_i j
      have hh := congrArg (fun D => D i j) he
      simp only [schur,of_apply,Matrix.mul_apply,transpose_apply] at hh
      simp only [transpose_apply,extend_zero,extend_side,← hh]
      exact (add_sub_cancel _ _).symm

private theorem next_bound (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (a b : Fin (n+1) → ℝ)
    (h : ∀ i j, M i j ≠ 0 → a i + b j ≤ a r + b c) (i j : Fin n)
    (hn : schur r c M i j ≠ 0) : a (r.succAbove i) + b (c.succAbove j) ≤ a r + b c := by
  by_cases he : M (r.succAbove i) (c.succAbove j) = 0
  · have hx : M (r.succAbove i) c ≠ 0 := by
      intro hx
      exact hn (by simp [schur,he,hx])
    have hy : M r (c.succAbove j) ≠ 0 := by
      intro hy
      exact hn (by simp [schur,he,hy])
    exact add_le_add (le_of_add_le_add_right (h _ _ hx)) (le_of_add_le_add_left (h _ _ hy))
  exact h _ _ he

/-- Triangular and score preservation can be obtained even before
assuming nonsingularity. The ordering assertions only address nonzero pivots. -/
theorem decompose (M : Matrix (Fin n) (Fin n) K) (a b : Fin n → ℝ) :
    ∃ (U V : Matrix (Fin n) (Fin n) K) (p q : Equiv.Perm (Fin n)),
      M = U * Vᵀ ∧ Supported U p a ∧ Supported V q b ∧ Lower U p ∧ Lower V q ∧
      (∀ i j, i < j → U (p j) j ≠ 0 → a (p j)+b (q j) ≤ a (p i)+b (q i)) ∧
      (∀ L : ℝ, (∀ i j, M i j ≠ 0 → a i + b j ≤ L) →
        ∀ j, U (p j) j ≠ 0 → a (p j)+b (q j) ≤ L) := by
  classical
  induction n with
  | zero =>
    exact ⟨0,0,1,1,Subsingleton.elim _ _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    let S := univ.filter (fun z : Fin (n+1) × Fin (n+1) => M z.1 z.2 ≠ 0)
    by_cases hz : S.Nonempty
    · obtain ⟨⟨r,c⟩,hne,hmax⟩ := exists_max_image S (fun z => a z.1+b z.2) hz
      have hp : M r c ≠ 0 := (mem_filter.mp hne).2
      have h (i j) (hn : M i j ≠ 0) : a i+b j ≤ a r+b c :=
        hmax (i,j) (mem_filter.mpr ⟨mem_univ _,hn⟩)
      obtain ⟨U,V,p,q,he,ha,hb,hl,hr,ho,hbound⟩ :=
        ih (schur r c M) (a ∘ r.succAbove) (b ∘ c.succAbove)
      have hs := hbound (a r + b c) (next_bound r c M a b h)
      have hx (i) (hi : M i c ≠ 0) : a i ≤ a r := le_of_add_le_add_right (h i c hi)
      have hy (j) (hj : M r j / M r c ≠ 0) : b j ≤ b c :=
        le_of_add_le_add_left (h r j (fun h => hj (by rw [h,zero_div])))
      refine ⟨_,_,prepend r p,prepend c q,factor r c U V M hp he,
        support_extend _ _ _ _ _ hx ha,support_extend _ _ _ _ _ hy hb,
        lower_extend _ _ _ _ hl,lower_extend _ _ _ _ hr,?_,?_⟩
      · intro i j hij
        induction j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j =>
          induction i using Fin.cases with
          | zero => simpa using hs j
          | succ i => simpa using ho i j (Fin.succ_lt_succ_iff.mp hij)
      · intro L hL j
        induction j using Fin.cases with
        | zero => simpa using fun _ : M r c ≠ 0 => hL r c hp
        | succ j =>
          simp only [prepend_succ,extend_side]
          exact fun h => (hs j h).trans (hL r c hp)
    · have hM : M = 0 := by
        ext i j
        exact not_not.mp fun h => hz ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
      refine ⟨0,0,1,1,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [hM,Supported,Lower]

#print axioms decompose

theorem diag_ne_zero (p : Equiv.Perm (Fin n)) (hl : Lower U p)
    (hu : U.det ≠ 0) : ∀ i, U (p i) i ≠ 0 := by
  have ht : (U.submatrix p id).IsLowerTriangular := fun i j h => hl i j h
  have hh : (U.submatrix p id).det ≠ 0 := by
    rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with he|he <;> simp [he,hu]
  rw [Matrix.det_of_isLowerTriangular _ ht] at hh
  exact fun i => prod_ne_zero_iff.mp hh i (mem_univ i)

/-- The determinant of the truncated triangular factor cannot vanish. -/
theorem prefix_det (p : Equiv.Perm (Fin n)) (hl : Lower U p)
    (hu : U.det ≠ 0) (k : ℕ) (h : k ≤ n) :
    (U.submatrix (fun j : Fin k => p (j.castLE h)) (Fin.castLE h)).det ≠ 0 := by
  rw [det_of_isLowerTriangular]
  · exact prod_ne_zero_iff.mpr fun i _ => diag_ne_zero U p hl hu (i.castLE h)
  · intro i j hij
    exact hl _ _ ((Fin.castLE_lt_castLE_iff h).mpr hij)

theorem prefix_mul (p q : Equiv.Perm (Fin n)) (hl : Lower U p)
    (k : ℕ) (h : k ≤ n) :
    (U*Vᵀ).submatrix (fun j : Fin k => p (j.castLE h)) (fun j : Fin k => q (j.castLE h)) =
      U.submatrix (fun j : Fin k => p (j.castLE h)) (Fin.castLE h) *
      (V.submatrix (fun j : Fin k => q (j.castLE h)) (Fin.castLE h))ᵀ := by
  ext i j
  simp only [submatrix_apply,Matrix.mul_apply,transpose_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)
  intro z hz
  have hz' : k ≤ z.val := le_of_not_gt fun hlt => hz ⟨⟨z.val,hlt⟩,rfl⟩
  have he : i.castLE h < z := show i.val < z.val from Nat.lt_of_lt_of_le i.isLt hz'
  rw [hl _ _ he,zero_mul]

/-- Every maximum weighted pivot prefix gives a nonsingular minor in
the original matrix. This includes the empty and full prefixes. -/
theorem flag (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (a b : Fin n → ℝ) :
    ∃ (U V : Matrix (Fin n) (Fin n) K) (p q : Equiv.Perm (Fin n)),
      M = U*Vᵀ ∧ (∀ i j, U i j ≠ 0 → a i ≤ a (p j)) ∧
      (∀ i j, V i j ≠ 0 → b i ≤ b (q j)) ∧
      Antitone (fun j => a (p j)+b (q j)) ∧
      ∀ (k : ℕ) (h : k ≤ n), (M.submatrix (fun j : Fin k => p (j.castLE h))
        (fun j : Fin k => q (j.castLE h))).det ≠ 0 := by
  obtain ⟨U,V,p,q,he,ha,hb,hl,hr,ho,_⟩ := decompose M a b
  rw [he,Matrix.det_mul,Matrix.det_transpose] at hM
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hM
  refine ⟨U,V,p,q,he,ha,hb,antitone_iff_forall_lt.mpr
    (fun i j h => ho i j h (diag_ne_zero U p hl hu j)),?_⟩
  intro k h
  rw [he,prefix_mul _ _ p q hl,det_mul,det_transpose]
  exact mul_ne_zero (prefix_det _ _ hl hu _ _) (prefix_det _ _ hr hv _ _)

#print axioms flag
end
end SmithPivotFlag
