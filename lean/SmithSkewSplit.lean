import SmithBiasedComplete

/-! Two directions on a binary leg. One can isolate the first from
the second at the cost of the light coordinate. -/

namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section

variable {K B : Type} [Field K] [Fintype B] [DecidableEq B]
    {p : Law Bit} {q : Law B} {x y : Bit → K}
    {M : Matrix (Bit × B) (Bit × B) K} {z : Bit × B → ℝ}

structure Probe (B K : Type) [Field K] where
  N : Matrix (Bit × B) (Bit × B) K
  f : Bit × B → ℝ
  i : Bit

def Probe.line (P : Probe B K) (M : Matrix (Bit × B) (Bit × B) K) (x : Bit → K) :=
  Matrix.of fun r s : B => ∑ i, (P.N * M) (P.i,r) (i,s) * x i

def Probe.fee (P : Probe B K) (q : Law B) := q.mean (fun r => P.f (P.i,r))

def Works (M : Matrix (Bit × B) (Bit × B) K) (z : Bit × B → ℝ) (q : Law B)
    (x : Bit → K) (P : Probe B K) :=
  Adapted q (P.line M x) ∧ ∀ i j,P.N i j ≠ 0 → z j ≤ P.f i

def Good (p : Law Bit) (x y : Bit → K) :=
  x 0 * y 1 - x 1 * y 0 ≠ 0 ∧ (p.w 0 = p.w 1 ∨ y 1 ≠ 0) ∧ p.w 0 ≤ p.w 1

theorem basis (h : Good p x y) :
    ∃ G : Mat K, Adapted p G ∧ (∀ i,G i 1 = y i) ∧
      ∃ a : K, ∀ i, G i 0 = x i - a * y i := by
  let a := x 1 / y 1
  let G : Mat K := !![x 0 - a*y 0, y 0; x 1 - a*y 1, y 1]
  refine ⟨G,⟨?_,?_⟩,fun i => by fin_cases i <;> rfl,a,fun i => by fin_cases i <;> rfl⟩
  · convert h.1 using 2
    simp [G,det_fin_two]
    ring
  intro i j he
  rcases h.2.1 with hq|hy
  · fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hq.le | exact hq.ge
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h.2.2 | skip
  exact (he (by simp [G,a,hy])).elim

theorem raise (q : Law B) (G : Mat K) (hg : Adapted p G) :
    Adapted (p.prod q) (G ⊗ₖ 1) := by
  refine ⟨?_,?_⟩
  · have he : G ⊗ₖ (1 : Matrix B B K) * (G⁻¹ ⊗ₖ 1) = 1 := by
      rw [← mul_kronecker_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.1),
        Matrix.one_mul,one_kronecker_one]
    exact det_ne_zero_of_right_inverse he
  intro i j hne
  have he : i.2 = j.2 := by by_contra hn; simp [hn] at hne
  have hn : G i.1 j.1 ≠ 0 := by intro h; simp [h] at hne
  simp only [Law.prod,he]
  exact mul_le_mul_of_nonneg_right (hg.2 _ _ hn) (q.nn _)

theorem compose {V W : Matrix (Bit × B) (Bit × B) K}
    (hv : Adapted (p.prod q) V) (hw : Adapted (p.prod q) W) :
    Adapted (p.prod q) (V*W) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero hv.1 hw.1,fun i j he => ?_⟩
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k,V i k * W k j ≠ 0 from he)
  exact (hv.2 i k (mul_ne_zero_iff.mp hk).1).trans (hw.2 k j (mul_ne_zero_iff.mp hk).2)

def reverse (i : Bit) : ℕ := if i = 0 then 1 else 0

theorem rev_inj : Function.Injective reverse := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [reverse]

theorem split (hm : Adapted (p.prod q) M) (h : Good p x y) (z : Bit × B → ℝ) :
    ∃ P Q : Probe B K, Works M z q x P ∧ P.line M y = 0 ∧ Works M z q y Q ∧
      p.w 0 * P.fee q + p.w 1 * Q.fee q ≤ (p.prod q).mean z := by
  obtain ⟨G,hg,hy,a,hx⟩ := basis h
  obtain ⟨N,σ,hσ,hz,hd,ho⟩ := arbitrary_split (compose hm (raise q G hg)) z (Bridge.key reverse q)
  let W := N * (M * (G ⊗ₖ 1))
  let P (i : Bit) : Probe B K := ⟨N,fun j => z (σ j),i⟩
  have hw (i j : Bit) (u v : B) : W (i,u) (j,v) =
      ∑ k,(N*M) (i,u) (k,v) * G k j := by
    unfold W
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  have hall (i) (u v : B) : (P i).line M y u v = W (i,u) (1,v) := by
    rw [hw]
    simp [P,Probe.line,hy]
  have he (u v : B) : W (0,u) (1,v) = 0 := by
    by_contra hn
    exact (by decide : ¬ reverse 0 ≤ reverse 1) (outer (ho _ _ hn))
  have h0 : (P 0).line M x = slice W 0 := by
    ext u v
    change (∑ k,(N*M) (0,u) (k,v) * x k) = W (0,u) (0,v)
    have h' := he u v
    rw [hw,Fin.sum_univ_two,hy,hy] at h'
    rw [hw,Fin.sum_univ_two,Fin.sum_univ_two,hx,hx]
    linear_combination a * h'
  have h1 : (P 1).line M y = slice W 1 := by ext u v; exact hall _ _ _
  refine ⟨P 0,P 1,⟨?_,hz⟩,?_,⟨?_,hz⟩,?_⟩
  · rw [h0]; exact diagonal_adapted rev_inj hd ho _
  · ext u v; exact (hall _ _ _).trans (he u v)
  · rw [h1]; exact diagonal_adapted rev_inj hd ho _
  rw [Law.prod_mean,Law.mean,Fin.sum_univ_two] at hσ
  exact hσ

#print axioms split
end
end SmithMixed.Flag.Joint.Skew
