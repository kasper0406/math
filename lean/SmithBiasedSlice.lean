import SmithBridgeSlice
import SmithUniformBondOblique

/-! Leading matrix slices of a passive tensor family. Two legs stay
active while one or more additional coordinates are exposed jointly. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}
    {l r : L} {k : ∀ i, A i → ℕ} {a : ∀ i,A i}
    {M : ∀ i, Matrix (A i × B i) (A i × B i) K}

def Hit (l r : L) (t : Chart E A) (a : ∀ i,A i) (e : E) :=
  ∀ i ∈ rest l r, t.ix i e = a i

def Leading (l r : L) (t : Chart E A) (w : E → K) (k : ∀ i,A i → ℕ) (a : ∀ i,A i) :=
  ∀ e, w e ≠ 0 → (∀ i ∈ rest l r, k i (a i) ≤ k i (t.ix i e)) → Hit l r t a e

open scoped Classical in
def cut (l r : L) (t : Chart E A) (w : E → K) (a : ∀ i,A i) (e : E) :=
  if Hit l r t a e then w e else 0

def blocks (M : ∀ i, Matrix (A i × B i) (A i × B i) K) (a : ∀ i,A i) :=
  fun i => slice (M i) (a i)

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] in
theorem cross_leading (h : l ≠ r) {w : E → K} (b : F → K) (hl : Leading l r t w k a)
    (ho : ∀ i ∈ rest l r, ∀ x y, M i x y ≠ 0 → k i x.1 ≤ k i y.1)
    (x : ∀ i,A i × B i) (y : ∀ i,B i) (hx : ∀ i ∈ rest l r, x i = (a i,y i)) :
    Bridge.cross (flat l r t (cut l r t w a)) (flat r l s (residue l r s b (blocks M a) y))
        ((M l).submatrix Prod.swap Prod.swap) (M r) (x l).swap (x r) =
      act (t.prod s) (fun u => w u.1 * b u.2) M x := by
  classical
  unfold Bridge.cross part
  simp only [flat_first,sum_mul_sum]
  rw [sum_comm]
  rw [act,Fintype.sum_prod_type (α₁ := E)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases hh : Hit l r t a e
  · have hm (i) (hi : i ∈ rest l r) :
        M i (x i) ((t.prod s).ix i (e,f)) = blocks M a i (y i) (s.ix i f) := by
      simp only [hx i hi,Chart.prod,hh i hi,blocks,slice,Matrix.of_apply]
    rw [prod_rest h,prod_congr rfl hm,Fintype.sum_prod_type,sum_comm]
    simp only [cut,hh,ite_true,residue,Chart.prod,Matrix.submatrix_apply,Prod.swap_swap,
      Prod.swap_prod_mk,ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq,mem_univ]
    ring
  simp only [cut,hh,ite_false,ite_self,mul_zero,zero_mul,sum_const_zero]
  symm
  by_contra hn
  obtain ⟨he,hp⟩ := mul_ne_zero_iff.mp hn
  apply hh (hl e (mul_ne_zero_iff.mp he).1 ?_)
  intro i hi
  have ha := ho i hi _ _ (prod_ne_zero_iff.mp hp i (mem_univ _))
  rwa [hx i hi] at ha

variable [Fintype I]

def mix (c : I → E → K) (u : I → K) (e : E) := ∑ i, u i * c i e

omit [DecidableEq L] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem active_mix {u : I → K} {j : J} {x : ∀ i,A i × B i}
    (h : act (t.prod s) (fun v => mix c u v.1 * d j v.2) M x ≠ 0) :
    Joint.union (t.prod s) (times c d) M x ≠ 0 := by
  have he : ∑ i, u i * act (t.prod s) (times c d (i,j)) M x =
      act (t.prod s) (fun v => mix c u v.1 * d j v.2) M x := by
    simp only [act,times,mix,mul_sum,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne h)
  exact active.mpr ⟨(i,j),(mul_ne_zero_iff.mp hi).2⟩

#print axioms cross_leading
end
end SmithMixed.Flag.Joint.Biased
