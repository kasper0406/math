import SmithPivotFlag
import SmithCompound

/-! A single pair of pivot flags attains the largest additive score
simultaneously for all nonvanishing minors, in every characteristic. -/
namespace SmithPivotFlag
open Matrix Finset SmithCompound Set.powersetCard
noncomputable section

variable {K : Type*} [Field K] {n k : ℕ}

private theorem first_le (h : k ≤ n) (f : Fin k ↪o Fin n) (i : Fin k) :
    i.castLE h ≤ f i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh := f.strictMono (Fin.castSucc_lt_succ (i:=i))
      exact show i.val+1 ≤ (f i.succ).val from Nat.lt_of_le_of_lt ih hh

private theorem score_minor (U : Matrix (Fin n) (Fin n) K)
    (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (hp : Supported U p a)
    (r f : Fin k → Fin n) (hd : (U.submatrix r f).det ≠ 0) :
    (∑ i, a (r i)) ≤ ∑ j, a (p (f j)) := by
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hh (i : Fin k) : U (r (σ i)) (f i) ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) i (mem_univ i)
  rw [← Equiv.sum_comp σ (fun i => a (r i))]
  exact sum_le_sum fun i _ => hp _ _ (hh i)

private theorem pair (U V : Matrix (Fin n) (Fin n) K)
    (r s : Fin k → Fin n) (hd : ((U*Vᵀ).submatrix r s).det ≠ 0) :
    ∃ f : Fin k ↪o Fin n, (U.submatrix r f).det ≠ 0 ∧ (V.submatrix s f).det ≠ 0 := by
  let e := (OrderIso.refl (Fin k)).toOrderEmbedding
  let full : Set.powersetCard (Fin k) k := ofFinEmbEquiv e
  have he : ofFinEmbEquiv.symm full = e := Equiv.symm_apply_apply _ _
  have hh : compound k ((U*Vᵀ).submatrix r s) full full ≠ 0 := by
    rw [compound, Matrix.of_apply,he]
    change (((U*Vᵀ).submatrix r s).submatrix id id).det ≠ 0
    simpa using hd
  rw [Matrix.submatrix_mul _ _ r id s Function.bijective_id,
    compound_mul, Matrix.mul_apply] at hh
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero hh
  rw [compound,compound,Matrix.of_apply,Matrix.of_apply,he] at hf
  refine ⟨ofFinEmbEquiv.symm f,left_ne_zero_of_mul hf,?_⟩
  rw [← det_transpose]
  exact right_ne_zero_of_mul hf

/-- Any score-supported decomposition ordered by paired scores bounds
every nonzero minor. Rows and columns may be supplied in arbitrary orders. -/
theorem minor_le {M U V : Matrix (Fin n) (Fin n) K}
    {a b : Fin n → ℝ} {p q : Equiv.Perm (Fin n)}
    (he : M = U*Vᵀ) (ha : Supported U p a) (hb : Supported V q b)
    (ho : Antitone (fun j => a (p j)+b (q j)))
    (h : k ≤ n) (r s : Fin k → Fin n) (hd : (M.submatrix r s).det ≠ 0) :
    (∑ i, (a (r i) + b (s i))) ≤
      ∑ i : Fin k, (a (p (i.castLE h)) + b (q (i.castLE h))) := by
  rw [he] at hd
  obtain ⟨f,hu,hv⟩ := pair U V r s hd
  rw [sum_add_distrib]
  refine (add_le_add (score_minor U p a ha r f hu) (score_minor V q b hb s f hv)).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => ho (first_le h f i)

/-- The same nested minor flags optimize every size at once. -/
theorem optimal (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (a b : Fin n → ℝ) :
    ∃ p q : Equiv.Perm (Fin n), Antitone (fun j => a (p j)+b (q j)) ∧
      ∀ (k : ℕ) (h : k ≤ n),
        (M.submatrix (fun j : Fin k => p (j.castLE h))
          (fun j : Fin k => q (j.castLE h))).det ≠ 0 ∧
        ∀ r s : Fin k → Fin n, (M.submatrix r s).det ≠ 0 →
          (∑ i, (a (r i) + b (s i))) ≤
            ∑ i : Fin k, (a (p (i.castLE h)) + b (q (i.castLE h))) := by
  obtain ⟨U,V,p,q,he,ha,hb,ho,hm⟩ := flag M hM a b
  exact ⟨p,q,ho,fun k h => ⟨hm k h,minor_le (p:=p) (q:=q) (a:=a) (b:=b) he ha hb ho h⟩⟩

#print axioms minor_le
#print axioms optimal
end
end SmithPivotFlag
