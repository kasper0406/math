import SmithUniformRigid

/-! Echelon normalization compatible with arbitrary test weights.
After fixing pivot columns, a row of level z is normalized on all the
pivots of rows of level at most z. Such a normalized representative
is unique within the orbit of weight-compatible row operations. -/
namespace SmithMixed.Flag.Optimal
open Price Matrix Finset
noncomputable section

variable {J K : Type} [Fintype J] [DecidableEq J] [Field K]
    {f : J → ℕ} {U : Matrix J J K} {z : J → ℝ}

theorem det_ordered (hf : Function.Injective f) (hu : U.BlockTriangular f) :
    U.det = ∏ i, U i i := by
  let : LinearOrder J := LinearOrder.lift' f hf
  exact det_of_isUpperTriangular (M := U) hu

omit [DecidableEq J] in
theorem zero_right {r : J → K} {i j : J} (hu : U.BlockTriangular f)
    (hr : ∀ k, r k ≠ 0 → f i ≤ f k) (h : f j < f i) :
    ∑ k, r k * U k j = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : r k = 0
  · rw [hk,zero_mul]
  · rw [hu (h.trans_le (hr k hk)),mul_zero]

theorem row (hf : Function.Injective f) (hu : U.BlockTriangular f)
    (hd : ∀ i, U i i ≠ 0) (z : J → ℝ) (i : J) (n : ℕ) :
    ∃ r : J → K, (∀ k, r k ≠ 0 → f i ≤ f k ∧ z k ≤ z i) ∧
      ∀ j, f j < n → z j ≤ z i → ∑ k, r k * U k j = (1 : Matrix J J K) i j := by
  induction n with
  | zero => exact ⟨0,fun _ h => (h rfl).elim,fun j h => (Nat.not_lt_zero (f j) h).elim⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih
    by_cases hj : ∃ j, f j = n ∧ f i ≤ f j ∧ z j ≤ z i
    · obtain ⟨j,hj,hij,hz⟩ := hj
      let a := ((1 : Matrix J J K) i j - ∑ k, r k * U k j) / U j j
      refine ⟨fun k => r k + if k = j then a else 0,fun k h => ?_,fun l hl _ => ?_⟩
      · by_cases hk : k = j
        · exact hk.symm ▸ And.intro hij hz
        exact hr k (by simpa [hk] using h)
      · simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | eq
        · rw [hu (hlt.trans_eq hj.symm),mul_zero,add_zero]
          exact he l hlt (by assumption)
        · rw [hf (eq.trans hj.symm)]
          unfold a
          rw [div_mul_cancel₀ _ (hd j)]
          ring
    · refine ⟨r,hr,fun j hl hz => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | eq
      · exact he j hlt hz
      have hh := lt_of_not_ge (fun h => hj ⟨j,eq,h,hz⟩)
      rw [zero_right hu (fun k h => (hr k h).1) hh,
        Matrix.one_apply_ne (show i ≠ j from fun he => hh.ne (congrArg f he.symm))]

def Normal (z : J → ℝ) (U : Matrix J J K) : Prop :=
  ∀ i j, z j ≤ z i → U i j = (1 : Matrix J J K) i j

theorem normalize (hf : Function.Injective f) (hu : U.BlockTriangular f)
    (hd : U.det ≠ 0) (z : J → ℝ) :
    ∃ R : Matrix J J K, (R*U).det ≠ 0 ∧ (∀ i j, R i j ≠ 0 → z j ≤ z i) ∧
      (R*U).BlockTriangular f ∧ Normal z (R*U) := by
  let n := univ.sup f + 1
  rw [det_ordered hf hu] at hd
  choose r hr he using fun i => row hf hu (fun j => prod_ne_zero_iff.mp hd j (mem_univ _)) z i n
  let R := Matrix.of r
  have hr' : R.BlockTriangular f :=
    fun i j h => by by_contra hn; exact h.not_ge (hr i j hn).1
  have hn : Normal z (R*U) := fun i j h =>
    he i j (Nat.lt_succ_of_le (le_sup (mem_univ j))) h
  refine ⟨R,?_,fun i j h => (hr i j h).2,hr'.mul hu,hn⟩
  rw [det_ordered hf (hr'.mul hu)]
  simp [fun i => hn i i le_rfl]

theorem unique (hf : Function.Injective f) (hu : U.BlockTriangular f)
    (hn : Normal z U) {V S : Matrix J J K} (hv : Normal z V)
    (he : V = S*U) (hs : S.BlockTriangular (fun i => -z i)) : V = U := by
  classical
  have h0 : (S-1)*U = V-U := by rw [sub_mul,one_mul,he]
  suffices S-1 = 0 by rw [this,zero_mul] at h0; exact sub_eq_zero.mp h0.symm
  ext i j
  by_contra hh
  let T := univ.filter fun k => (S-1) i k ≠ 0
  obtain ⟨k,hk,hmin⟩ := exists_min_image T f ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  have hk' := (mem_filter.mp hk).2
  have hz : z k ≤ z i := by
    by_contra! h
    exact hk' (by simp [hs (i := i) (j := k) (neg_lt_neg h),
      Matrix.one_apply_ne (ne_of_apply_ne z h.ne)])
  have heq : ((S-1)*U) i k = 0 := by rw [h0,Matrix.sub_apply,hv i k hz,hn i k hz,sub_self]
  rw [mul_apply,sum_eq_single k] at heq
  · exact hk' (by simpa [hn k k le_rfl] using heq)
  · intro j _ hj
    by_cases hs' : (S-1) i j = 0
    · rw [hs',zero_mul]
    have hlt : f k < f j := (hmin j (mem_filter.mpr ⟨mem_univ _,hs'⟩)).lt_of_ne (hf.ne hj.symm)
    rw [hu hlt,mul_zero]
  · simp

#print axioms normalize
#print axioms unique
end
end SmithMixed.Flag.Optimal
