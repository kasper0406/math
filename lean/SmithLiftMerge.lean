import SmithLiftExposed

/-! Equivalent charts may repeat the same index with multiple
coefficients. The finite certificates only see their sum. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L E I D : Type} [Field K] [Fintype E] [Fintype D]
    {A : L → Type} {t : Chart E A} {s : Chart D A} {c : I → E → K}
    {n : ℕ} {a : L → ℕ}

open scoped Classical in
def merge (h : E → D) (c : I → E → K) (j : I) (x : D) :=
  ∑ e, if h e = x then c j e else 0

theorem merge_test (h : E → D) (c : I → E → K) (j : I) (v : D → K) :
    ∑ i, merge h c j i * v i = ∑ e, c j e * v (h e) := by
  classical
  simp only [merge,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp

theorem merge_evaluate (h : E → D) (he : ∀ l e, s.ix l (h e) = t.ix l e)
    (j : Word n I) (u : Grid a A) (F : Extended n a A → K) :
    evaluate s (merge h c) j u F = evaluate t c j u F := by
  classical
  unfold evaluate
  simp only [tensorCoeff,merge,Fintype.prod_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun k => h (x k))]
  · have hh (l : L) : (tensorChart n s).ix l (fun k => h (x k)) =
        (tensorChart n t).ix l x := funext fun k => he l (x k)
    simp only [ite_true,hh]
  · intro y _ hne
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ k) (by exact ite_eq_right (Ne.symm hk)),zero_mul]
  · simp

theorem merge_rows_iff [Fintype L] [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {p : ∀ l, Law (A l)}
    (h : E → D) (he : ∀ l e, s.ix l (h e) = t.ix l e) :
    SparseRows s (merge h c) p ↔ SparseRows t c p := by
  simp only [sparse_iff,SparseHit,Hit,merge_evaluate h he]

#print axioms merge_rows_iff
end
end SmithMixed.Flag.Joint.Highest
