import SmithUniformBondOblique

/-! A passive family after a local change of basis on one factor.
Grouped competitors remain entirely unrestricted. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}

def grid (A : L → Type) : Chart (∀ l,A l) A where
  ix l x := x l
  c _ := 0

def post (t : Chart E A) (c : I → E → K) (G : ∀ l, Matrix (A l) (A l) K)
    (j : I) (x : ∀ l,A l) := act t (c j) G x

variable (G : ∀ l, Matrix (A l) (A l) K)

omit [∀ l, DecidableEq (A l)] in
theorem twisted (a : E → K) (b : F → K) (t : Chart E A) (s : Chart F B)
    (W : ∀ l, Matrix (A l × B l) (A l × B l) K) (x : ∀ l, A l × B l) :
    act ((grid A).prod s) (fun u => act t a G u.1 * b u.2) W x =
      act (t.prod s) (fun u => a u.1 * b u.2)
        (fun l => W l * ((G l) ⊗ₖ 1)) x := by
  classical
  have he (l) (i : A l) (j : B l) :
      (W l * ((G l) ⊗ₖ (1 : Matrix (B l) (B l) K))) (x l) (i,j) =
        ∑ y, W l (x l) (y,j) * G l y i := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [act,Fintype.sum_prod_type,Chart.prod,grid,he,Fintype.prod_sum,prod_mul_distrib,
    sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by ring

theorem transport (hg : ∀ l, (G l).det ≠ 0)
    (hu : ∀ l i j, (p l).w i = (p l).w j)
    (h : Balanced ((grid A).prod s) (times (post t c G) d) (paired p q)) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  let U (l : L) : Matrix (A l × B l) (A l × B l) K := (G l)⁻¹ ⊗ₖ 1
  let V (l : L) : Matrix (A l × B l) (A l × B l) K := G l ⊗ₖ 1
  have hinv (l) : U l * V l = 1 := by
    unfold U V
    rw [← mul_kronecker_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg l)),
      Matrix.one_mul,one_kronecker_one]
  intro M hm
  let W := fun l => M l * U l
  have hW (l) : Adapted (paired p q l) (W l) := by
    refine ⟨?_,?_⟩
    · rw [show W l = _ from rfl,Matrix.det_mul]
      exact mul_ne_zero (hm l).1 (det_ne_zero_of_right_inverse (hinv l))
    intro i j hne
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k, M l i k * U l k j ≠ 0 from hne)
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hk
    have he : k.2 = j.2 := by
      by_contra hn
      simp [U,hn] at hb
    refine ((hm l).2 i k ha).trans_eq ?_
    simp only [paired,Law.prod,he,hu l k.1 j.1]
  have hw : union ((grid A).prod s) (times (post t c G) d) W =
      union (t.prod s) (times c d) M := by
    have hact (i : I × J) x :
        act ((grid A).prod s) (times (post t c G) d i) W x =
          act (t.prod s) (times c d i) M x := by
      unfold times post
      rw [twisted]
      have hmw (l) : W l * (G l ⊗ₖ (1 : Matrix (B l) (B l) K)) = M l := by
        change M l * U l * V l = _
        rw [Matrix.mul_assoc,hinv,Matrix.mul_one]
      simp only [hmw]
    funext x
    unfold Joint.union
    congr 1
    exact propext (exists_congr fun j => not_congr (iff_of_eq (congrArg (· = 0) (hact j x))))
  rw [← hw]
  exact h W hW

#print axioms transport
end
end SmithMixed.Flag.Joint.Branch
