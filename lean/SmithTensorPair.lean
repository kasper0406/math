import SmithTensorWitness

/-! Independent slot permutations, products of one-factor certificates and
the invariant-cover obstruction. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K D D' : Type} [Field K] {n : ℕ}

abbrev Slots (n : ℕ) := Equiv.Perm (Fin n)

def shift (a : Slots n) : Equiv.Perm (Word n D) where
  toFun x k := x (a k)
  invFun x k := x (a.symm k)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

def shuffle (a : Slots n × Slots n) : Equiv.Perm (Word n (D × D')) where
  toFun x k := ((x (a.1 k)).1,(x (a.2 k)).2)
  invFun x k := ((x (a.1.symm k)).1,(x (a.2.symm k)).2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

def together (F : Word n D → K) (G : Word n D' → K) (x : Word n (D × D')) :=
  F (fun k => (x k).1) * G (fun k => (x k).2)

theorem shuffle_together (F : D → K) (G : D' → K) (a : Slots n × Slots n)
    (x : Word n (D × D')) :
    (∏ k, F ((shuffle a x) k).1 * G ((shuffle a x) k).2) =
      ∏ k, F (x k).1 * G (x k).2 := by
  rw [prod_mul_distrib,prod_mul_distrib]
  exact congrArg₂ (· * ·) (Equiv.prod_comp a.1 (fun k => F (x k).1))
    (Equiv.prod_comp a.2 (fun k => G (x k).2))

variable [Fintype D] [Fintype D']

theorem Witness.pair {p : Law D} {q : Law D'} {F : Word n D → K} {G : Word n D' → K}
    {r : ℝ} (hr : 0 ≤ r)
    (hf : Witness (words n p) F shift r) (hg : Witness (words n q) G shift r) :
    Witness (words n (p.prod q)) (together F G) shuffle (r*r) := by
  obtain ⟨I,fi,di,b,B,T,hb,hrb,hw,ht⟩ := hf
  obtain ⟨J,fj,dj,c,C,U,hc,hrc,hv,hu⟩ := hg
  refine ⟨I × J,inferInstance,inferInstance,b*c,
    Matrix.of (fun i x => together (B i.1) (C i.2) x),
    Matrix.of (fun i a => T i.1 a.1 * U i.2 a.2),mul_nonneg hb hc,?_,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,mul_mul_mul_comm]
    exact mul_le_mul hrb hrc hr (hr.trans hrb)
  · intro i x hx
    simp only [Matrix.of_apply,together,mul_ne_zero_iff] at hx
    simp only [words,Law.prod,prod_mul_distrib]
    exact mul_le_mul (hw _ _ hx.1) (hv _ _ hx.2) hc (hb.trans (hw _ _ hx.1))
  · intro i j x
    have hh := congrArg₂ (· * ·)
      (ht i.1 j.1 (fun k => (x k).1)) (hu i.2 j.2 (fun k => (x k).2))
    rw [Finset.sum_mul_sum] at hh
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hh.trans ?_)
    · refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      simp only [of_apply,together,shuffle,Equiv.coe_fn_mk,shift]
      ring
    · by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;>
        simp [hi,hj,Prod.ext_iff,together]

variable {L E E' I J : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype E']
    {A A' : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (A' l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (A' l)]
    {t : Chart E A} {s : Chart E' A'} {c : I → E → K} {d : J → E' → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (A' l)}

omit [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, Fintype (A' l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (A' l)] in
theorem act_shuffle (M : ∀ l, Matrix (Word n (A l × A' l)) (Word n (A l × A' l)) K)
    (a : Slots n × Slots n) (j : Word n (I × J)) (x : ∀ l, Word n (A l × A' l)) :
    act (tensorChart n (t.prod s)) (tensorCoeff n (times c d) j)
      (fun l => (M l).submatrix id (shuffle a)) x =
    act (tensorChart n (t.prod s)) (tensorCoeff n (times c d) (shuffle a j)) M x := by
  have he (e : Word n (E × E')) :
      tensorCoeff n (times c d) (shuffle a j) (shuffle a e) =
      tensorCoeff n (times c d) j e := by
    simp only [tensorCoeff,times,prod_mul_distrib]
    exact congrArg₂ (· * ·) (Equiv.prod_comp a.1 (fun k => c (j k).1 (e k).1))
      (Equiv.prod_comp a.2 (fun k => d (j k).2 (e k).2))
  unfold act
  rw [← Equiv.sum_comp (shuffle (D := E) (D' := E') a)
    (fun e => tensorCoeff n (times c d) (shuffle a j) e *
      ∏ l, M l (x l) ((tensorChart n (t.prod s)).ix l e))]
  exact sum_congr rfl fun e _ => by rw [he]; rfl

omit [DecidableEq L] in
theorem admissible_shuffle {M : ∀ l, Matrix (Word n (A l × A' l)) (Word n (A l × A' l)) K}
    {z : ∀ l, Word n (A l × A' l) → ℝ}
    (h : Admissible (tensorChart n (t.prod s)) (tensorCoeff n (times c d))
      (fun l => words n (paired p q l)) M z)
    (a : Slots n × Slots n) :
    Admissible (tensorChart n (t.prod s)) (tensorCoeff n (times c d))
      (fun l => words n (paired p q l)) (fun l => (M l).submatrix id (shuffle a)) z := by
  refine ⟨fun l => ⟨?_,fun i j hij => ?_⟩,fun j x hx => ?_⟩
  · rw [det_permute']
    exact mul_ne_zero (Units.map (Int.castRingHom K).toMonoidHom _).ne_zero (h.1 l).1
  · exact ((h.1 l).2 i (shuffle a j) hij).trans_eq
      (shuffle_together (p l).w (q l).w a j)
  · rw [act_shuffle] at hx
    exact h.2 _ _ hx


def pairing (t : Chart E A) (c : E → K) (F : ∀ l, A l → K) :=
  ∑ e, c e * ∏ l, F l (t.ix l e)

omit [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, Fintype (A' l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (A' l)] in
theorem pairing_pair (t : Chart E A) (s : Chart E' A') (c : I → E → K) (d : J → E' → K)
    (j : Word n I) (k : Word n J) (F : ∀ l, Word n (A l) → K)
    (G : ∀ l, Word n (A' l) → K) :
    pairing (tensorChart n (t.prod s)) (tensorCoeff n (times c d) (fun i => (j i,k i)))
      (fun l => together (F l) (G l)) =
    pairing (tensorChart n t) (tensorCoeff n c j) F *
      pairing (tensorChart n s) (tensorCoeff n d k) G := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => E')
  unfold pairing
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  simp only [tensorChart,tensorCoeff,Chart.prod,times,together,prod_mul_distrib,e,
    Equiv.arrowProdEquivProdArrow_symm_apply]
  ring

theorem pairing_change (t : Chart E A) (c : E → K) (F : ∀ l, A l → K)
    (N : ∀ l, Matrix (A l) (A l) K) (hn : ∀ l, (N l).det ≠ 0) :
    pairing t c F = ∑ x : ∀ l, A l,
      (∏ l, ∑ k, F l k * (N l)⁻¹ k (x l)) * act t c N x := by
  have he (l : L) (i : A l) :
      ∑ a, (∑ k, F l k * (N l)⁻¹ k a) * N l a i = F l i := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,← Matrix.mul_apply,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn l))]
    change ∑ k, F l k * (1 : Matrix (A l) (A l) K) k i = F l i
    simp [Matrix.one_apply]
  simp only [act,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_left_comm _ (c e),← mul_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l a => (∑ k, F l k * (N l)⁻¹ k a) * N l a (t.ix l e))]
  simp only [he]

/-- A detectable tensor on which the symmetry acts admits no cheaper
canonical cover than the guaranteed one-leg witness weight. -/
theorem obstruction [Nonempty L] {H : Type} [Fintype H] {σ : ∀ l, H → Equiv.Perm (A l)}
    {r : ℝ} {M : ∀ l, Matrix (A l) (A l) K} {z : ∀ l, A l → ℝ}
    (h : Admissible t c p M z)
    (hu : ∀ a l, ((M l).submatrix id (σ l a) * (M l)⁻¹).BlockTriangular (fun i => -z l i))
    {F : ∀ l, A l → K} {j : I} (hf : pairing t (c j) F ≠ 0)
    (hw : ∀ l, Witness (p l) (F l) (σ l) r) :
    r ≤ expense p z := by
  rw [pairing_change _ _ _ M (fun l => (h.1 l).1)] at hf
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hc,ha⟩ := mul_ne_zero_iff.mp hx
  have hs := h.2 j _ ha
  have hl : ∃ l, 0 ≤ z l (x l) := by
    by_contra! hh
    exact hs.not_gt (sum_neg (fun l _ => hh l) univ_nonempty)
  obtain ⟨l,hl⟩ := hl
  exact ((hw l).lower (h.1 l) (z l) (fun a => hu a l) (x l) hl
    (prod_ne_zero_iff.mp hc l (mem_univ _))).trans
      (single_le_sum (f := fun i => (p i).mean (Real.exp ∘ z i))
        (fun i _ => sum_nonneg fun k _ => mul_nonneg ((p i).nn k) (Real.exp_pos _).le)
        (mem_univ l))

#print axioms Witness.pair
#print axioms admissible_shuffle
#print axioms pairing_pair
#print axioms pairing_change
#print axioms obstruction
end
end SmithMixed.Flag.Joint
