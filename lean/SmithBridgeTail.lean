import SmithBridgeOffset

/-! Slicing off the spectator legs of a filtered tensor family. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

def rest (l r : L) := ((univ : Finset L).erase l).erase r

@[to_additive]
theorem prod_rest {R : Type} [CommMonoid R] (h : l ≠ r) (u : L → R) :
    ∏ i, u i = u l * u r * ∏ i ∈ rest l r, u i := by
  unfold rest
  rw [← mul_prod_erase _ _ (mem_univ l),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ r⟩),mul_assoc]

theorem replaceTwo {V : L → Type} (h : l ≠ r) (z : ∀ i, V i) (x : V l) (y : V r) :
    ∃ w : ∀ i, V i, w l = x ∧ w r = y ∧ ∀ i ∈ rest l r, w i = z i := by
  refine ⟨Function.update (Function.update z l x) r y,by simp [h],by simp,?_⟩
  intro i hi
  simp only [rest,mem_erase] at hi
  simp [hi.1,hi.2.1]

def residue (l r : L) (s : Chart F B) (d : F → K) (D : ∀ i, Matrix (B i) (B i) K)
    (y : ∀ i, B i) (f : F) :=
  d f * ∏ i ∈ rest l r, D i (y i) (s.ix i f)

omit [∀ i, DecidableEq (A i)] in
theorem entry_left (h : l ≠ r) (t : Chart E A) (c : E → K)
    (M : ∀ i, Matrix (A i) (A i) K) (x : ∀ i, A i)
    (hm : ∀ e i, i ∈ rest l r → M i (x i) (t.ix i e) = 1) :
    value (flat l r t c) (M l) (M r) (x l) (x r) = act t c M x := by
  classical
  unfold value
  simp only [flat_first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_rest h,prod_eq_one (hm e)]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

omit [∀ i, DecidableEq (B i)] in
theorem entry_right (h : l ≠ r) (s : Chart F B) (d : F → K)
    (M D : ∀ i, Matrix (B i) (B i) K) (x : ∀ i, B i)
    (hm : ∀ i ∈ rest l r, M i = D i) :
    value (flat r l s (residue l r s d D x)) (M r) (M l) (x r) (x l) = act s d M x := by
  classical
  unfold value
  simp only [flat_first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_rest h,prod_congr (s₂ := rest l r) (g := fun i => D i (x i) (s.ix i e))
    rfl (fun i hi => by rw [hm i hi])]
  simp only [residue,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] in
theorem cross_rest (h : l ≠ r) (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (M : ∀ i, Matrix (A i × B i) (A i × B i) K) (x : ∀ i, A i × B i)
    (D : ∀ i, Matrix (B i) (B i) K) (y : ∀ i, B i)
    (hm : ∀ e f i, i ∈ rest l r →
      M i (x i) ((t.prod s).ix i (e,f)) = D i (y i) (s.ix i f)) :
    cross (flat l r t c) (flat r l s (residue l r s d D y))
        ((M l).submatrix Prod.swap Prod.swap) (M r) (x l).swap (x r) =
      act (t.prod s) (fun u => c u.1 * d u.2) M x := by
  classical
  unfold Bridge.cross part
  simp only [flat_first,sum_mul_sum]
  rw [sum_comm]
  rw [act,Fintype.sum_prod_type (α₁ := E)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_rest h,prod_congr rfl (hm e f),Fintype.sum_prod_type,sum_comm]
  simp only [residue,Chart.prod,Matrix.submatrix_apply,Prod.swap_swap,Prod.swap_prod_mk,
    ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

#print axioms cross_rest
end
end SmithMixed.Flag.Bridge
