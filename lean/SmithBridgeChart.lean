import SmithBridgeCross

/-! Conversion between charts with possibly repeated coordinates
and scalar matrices. The right input is read in reverse leg order. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K L E F : Type} [Field K] [Fintype L] {l r : L}

structure Two (l r : L) : Prop where
  ne : l ≠ r
  all : ∀ i, i = l ∨ i = r

omit [Fintype L] in
theorem Two.symm (h : Two l r) : Two r l := ⟨h.ne.symm,fun i => (h.all i).symm⟩

theorem Two.sum {R : Type} [AddCommMonoid R] (h : Two l r) (u : L → R) :
    ∑ i, u i = u l + u r := by
  classical
  have he : (univ : Finset L) = {l,r} := by ext i; simp [h.all i]
  rw [he,sum_pair h.ne]

theorem Two.prod {R : Type} [CommMonoid R] (h : Two l r) (u : L → R) :
    ∏ i, u i = u l * u r := by
  classical
  have he : (univ : Finset L) = {l,r} := by ext i; simp [h.all i]
  rw [he,prod_pair h.ne]

omit [Fintype L] in
theorem Two.pair {T : L → Type} (h : Two l r) (x : T l) (y : T r) :
    ∃ z : ∀ i, T i, z l = x ∧ z r = y := by
  classical
  have hh (i : L) : Nonempty (T i) := by
    rcases h.all i with rfl | rfl
    · exact ⟨x⟩
    exact ⟨y⟩
  let z := fun i => Classical.choice (hh i)
  exact ⟨Function.update (Function.update z l x) r y,by simp [h.ne],by simp⟩

variable [Fintype E] [Fintype F] {A B : L → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open scoped Classical in
def flat (l r : L) (t : Chart E A) (c : E → K) (i : A l) (j : A r) :=
  ∑ e, if t.ix l e = i ∧ t.ix r e = j then c e else 0

omit [Fintype L] in
theorem flat_first (l r : L) (t : Chart E A) (c : E → K) (b : A r) (v : A l → K)
    [DecidableEq (A r)] :
    ∑ a, v a * flat l r t c a b =
      ∑ e, if t.ix r e = b then v (t.ix l e) * c e else 0 := by
  classical
  simp only [flat,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : t.ix r e = b <;> simp [h,mul_ite]

theorem Two.entry (h : Two l r) (t : Chart E A) (c : E → K)
    (M : ∀ i, Matrix (A i) (A i) K) (x : ∀ i, A i) :
    value (flat l r t c) (M l) (M r) (x l) (x r) = act t c M x := by
  classical
  unfold value
  simp only [flat_first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [h.prod]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

theorem Two.cross (h : Two l r) (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (M : ∀ i, Matrix (A i × B i) (A i × B i) K) (x : ∀ i, A i × B i) :
    cross (flat l r t c) (flat r l s d) ((M l).submatrix Prod.swap Prod.swap) (M r)
        (x l).swap (x r) =
      act (t.prod s) (fun u => c u.1 * d u.2) M x := by
  classical
  unfold Bridge.cross part
  simp only [flat_first,sum_mul_sum]
  rw [sum_comm]
  rw [act,Fintype.sum_prod_type (α₁ := E)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [h.prod,Fintype.sum_prod_type,sum_comm]
  simp only [Chart.prod,Matrix.submatrix_apply,Prod.swap_swap,Prod.swap_prod_mk,
    ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

theorem swap_adapted {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : Law X} {q : Law Y} {M : Matrix (X × Y) (X × Y) K} (h : Adapted (p.prod q) M) :
    Adapted (q.prod p) (M.submatrix Prod.swap Prod.swap) := by
  refine ⟨?_,fun i j he => ?_⟩
  · exact (Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _) M).trans_ne h.1
  simpa only [Law.prod,Prod.fst_swap,Prod.snd_swap,mul_comm (p.w _)] using h.2 i.swap j.swap he

#print axioms Two.cross
end
end SmithMixed.Flag.Bridge
