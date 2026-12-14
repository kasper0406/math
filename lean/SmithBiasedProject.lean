import SmithBiasedRay

/-! Isolating a projected tuple ignores any comparabilities along one
entire leg. The partner undergoes an adapted change of basis there. -/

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

variable {g : ∀ i,A r → A i}
    {f : B l → ℕ} {u : A l × B l → ℝ}

def Separate (l r : L) (g : ∀ i,A r → A i) (k : ∀ i,A i → ℕ) :=
  ∀ w v, (∀ i, i ≠ l → k i (g i w) ≤ k i (g i v)) → w = v

def response (l r : L) (t : Chart E A) (c : I → E → K) (w : A r)
    (N : Matrix (A l × B l) (A l × B l) K)
    (a : B l → A l) (j : B l → I) : Matrix (B l) (B l) K :=
  Matrix.of fun y z => probe l r t c w (j y) (fun i => N (a y,y) (i,z))

omit [DecidableEq L] [Fintype L] [∀ i,Fintype (A i)] in
theorem response_adapted {w : A r} {N : Matrix (A l × B l) (A l × B l) K}
    {a : B l → A l} {j : B l → I}
    (hi : Function.Injective f) (ho : Compatible f (q l))
    (hm : ∀ x y, N x y ≠ 0 → f x.2 ≤ f y.2)
    (he : ∀ y, probe l r t c w (j y) (fun i => N (a y,y) (i,y)) ≠ 0) :
    Adapted (q l) (response l r t c w N a j) := by
  have hh (x y) (hn : response l r t c w N a j x y ≠ 0) : f x ≤ f y := by
    obtain ⟨e,_,h⟩ := exists_ne_zero_of_sum_ne_zero hn
    split at h
    · exact hm _ _ (mul_ne_zero_iff.mp h).2
    contradiction
  refine ⟨?_,fun i j h => le_of_not_gt fun h' => (ho j i h').not_ge (hh _ _ h)⟩
  rw [tri_det hi hh]
  exact prod_ne_zero_iff.mpr fun y _ => he y

def reply (l r : L) (t : Chart E A) (c : I → E → K) (g : ∀ i,A r → A i) (w : A r)
    (M : ∀ i,Matrix (A i × B i) (A i × B i) K) (a : B l → A l) (j : B l → I) :=
  Function.update (fun i => slice (M i) (g i w)) l (response l r t c w (M l) a j)

omit [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] in
theorem reply_act (hg : Follows l r t c g) (hk : Separate l r g k)
    (hm : ∀ i,i ≠ l → ∀ u v, M i u v ≠ 0 → k i u.1 ≤ k i v.1)
    (w : A r) (a : B l → A l) (j : B l → I) (b : F → K) (y : ∀ i,B i)
    (x : ∀ i,A i × B i) (hl : x l = (a (y l),y l))
    (hr : ∀ i,i ≠ l → x i = (g i w,y i)) :
    act s b (reply l r t c g w M a j) y =
      act (t.prod s) (fun u => c (j (y l)) u.1 * b u.2) M x := by
  classical
  unfold act
  rw [Fintype.sum_prod_type,sum_comm (s := (univ : Finset E))]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ l)]
  simp only [reply,Function.update_self,response,Matrix.of_apply,probe,sum_mul,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases hc : c (j (y l)) e = 0
  · simp [hc]
  split
  · rename_i he
    rw [← mul_prod_erase _ (fun i => M i (x i) ((t.prod s).ix i (e,v))) (mem_univ l),hl]
    have heq (i) (hi : i ∈ univ.erase l) :
        M i (x i) ((t.prod s).ix i (e,v)) =
        reply l r t c g w M a j i (y i) (s.ix i v) := by
      have hh := (mem_erase.mp hi).1
      simp only [reply,Function.update_of_ne hh,hr i hh,Chart.prod,hg _ _ hc i hh,he,
        slice,Matrix.of_apply]
    rw [prod_congr rfl heq]
    simp only [reply,Chart.prod,response,probe]
    ring
  rename_i hne
  simp only [zero_mul,mul_zero]
  symm
  by_contra hn
  apply hne
  symm
  apply hk
  intro i hi
  have hh := hm i hi _ _ (prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2 i (mem_univ _))
  simpa only [hr i hi,Chart.prod,hg _ _ hc i hi] using hh

#print axioms response_adapted
#print axioms reply_act
end
end SmithMixed.Flag.Joint.Biased
