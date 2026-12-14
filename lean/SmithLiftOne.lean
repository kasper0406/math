import SmithLiftSlice

/-! No invariant-theoretic hypotheses for one nonsingleton active leg.
Passive dimensions, repetitions of chart entries and field characteristic
are unrestricted. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset Matrix
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L]
    [Fintype E] [Fintype I] {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

theorem passive_spans (o : L) (hs : ∀ l, l ≠ o → Subsingleton (A l))
    (hp : ∀ i, 0 < (p o).w i) (h : Balanced t c p) (x : A o) :
    ∃ w, ∀ i, lin (merge (t.ix o) c) w i = if x = i then 1 else 0 := by
  apply passive_basis
  intro v hv
  obtain ⟨j,y,he⟩ := full_slice o hp h v hv
  refine ⟨j,?_⟩
  rw [merge_test]
  refine Eq.trans_ne (sum_congr rfl fun e _ => ?_) he
  have hh : ∏ l ∈ univ.erase o, (1 : Matrix (A l) (A l) K) (y l) (t.ix l e) = 1 := by
    refine prod_eq_one fun l hl => ?_
    have he := (hs l (mem_erase.mp hl).1).elim (y l) (t.ix l e)
    rw [he,one_apply_eq]
  rw [hh,mul_one]

theorem one_rows (o : L) (hs : ∀ l, l ≠ o → Subsingleton (A l))
    (hr : Rational p) (hp : ∀ i, 0 < (p o).w i) (h : Balanced t c p) :
    SparseRows t c p := by
  classical
  have hne (l : L) : Nonempty (A l) := by
    obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero ((p l).total.trans_ne one_ne_zero)
    exact ⟨i⟩
  let a := fun l => Classical.choice (hne l)
  let s : Chart (A o) A := ⟨fun l x => Function.update a o x l,fun _ => 0⟩
  have he (l : L) (e : E) : s.ix l (t.ix o e) = t.ix l e := by
    by_cases hl : l = o
    · subst l; simp [s]
    exact (hs l hl).elim _ _
  apply (merge_rows_iff (t.ix o) he).mp
  have hm (l : L) : (p o).map (s.ix l) = p l := by
    apply Law.ext_mean
    intro w
    rw [Law.mean_map]
    by_cases hl : l = o
    · subst l
      simp [s]
    have hc : w = fun _ => w (a l) := funext fun i => congrArg w ((hs l hl).elim _ _)
    rw [hc,Law.mean_const,Law.mean_const]
  apply leading_rows (g := fun _ _ => 0) hr hm
  intro x _
  obtain ⟨w,hw⟩ := passive_spans o hs hp h x
  exact ⟨w,by simp [hw],fun y hy hy' => absurd (by simp [hw,Ne.symm hy']) hy⟩

theorem no_rows [IsEmpty L] (hr : Rational p) (h : Balanced t c p) :
    SparseRows t c p := by
  classical
  obtain ⟨w,_,ha⟩ := h (fun _ => 1) (fun l => isEmptyElim l)
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (w.total.trans_ne one_ne_zero)
  obtain ⟨j,hj⟩ := active.mp (ha x (lt_of_le_of_ne (w.nn x) (Ne.symm hx)))
  let s : Chart Unit A := ⟨fun l => isEmptyElim l,fun _ => 0⟩
  let q : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  apply (merge_rows_iff (s := s) (t := t) (fun _ => ()) (fun l => isEmptyElim l)).mp
  apply leading_rows (g := fun _ _ => 0) (q := q) hr (fun l => isEmptyElim l)
  intro x _
  refine ⟨fun i => if j = i then 1 else 0,?_,fun y _ h => (h (Subsingleton.elim _ _)).elim⟩
  simpa [lin,merge,act] using hj

theorem rationalRows_subsingleton (K L : Type) [Field K] [Fintype L] [DecidableEq L]
    [Subsingleton L] : RationalRows K L := by
  intro I E _ _ A _ _ t c p hr hp h
  rcases isEmpty_or_nonempty L with hL | hL
  · exact no_rows hr h
  obtain ⟨o⟩ := hL
  exact one_rows o (fun l hl => (hl (Subsingleton.elim _ _)).elim) hr (hp o) h

theorem rationalRows_one (K L : Type) [Field K] [Fintype L] [DecidableEq L]
    [Unique L] : RationalRows K L := by
  intro I E _ _ A _ _ t c p hr hp h
  exact one_rows default (fun l hl => (hl (Subsingleton.elim _ _)).elim) hr (hp default) h

#print axioms passive_spans
#print axioms one_rows
#print axioms rationalRows_subsingleton
#print axioms rationalRows_one
end
end SmithMixed.Flag.Joint.Highest
