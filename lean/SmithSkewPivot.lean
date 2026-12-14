import SmithSkewRank

/-! When x is supported on the light bit, reverse the elimination
order and separate y at its own weight. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section

variable {K B : Type} [Field K] [Fintype B] [DecidableEq B]
    {p : Law Bit} {q : Law B} {x y : Bit → K}
    {M : Matrix (Bit × B) (Bit × B) K} {z : Bit × B → ℝ}

theorem pivot (hm : Adapted (p.prod q) M) (h : Good p x y) (hx : x 1 = 0)
    (z : Bit × B → ℝ) :
    ∃ P Q : Probe B K, Works M z q x P ∧ Works M z q y Q ∧ Q.line M x = 0 ∧
      p.w 0 * P.fee q + p.w 1 * Q.fee q ≤ (p.prod q).mean z := by
  let G : Mat K := !![x 0,y 0;x 1,y 1]
  have hg : Adapted p G := by
    refine ⟨by simpa [G,det_fin_two,hx] using h.1,?_⟩
    intro i j he
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h.2.2 | skip
    exact (he (by simp [G,hx])).elim
  have ha (j) : G j 0 = x j := by fin_cases j <;> rfl
  have hb (j) : G j 1 = y j := by fin_cases j <;> rfl
  obtain ⟨N,σ,hσ,hz,hd,ho⟩ := arbitrary_split (compose hm (raise q G hg)) z (Bridge.key Fin.val q)
  let W := N * (M * (G ⊗ₖ 1))
  let P (i : Bit) : Probe B K := ⟨N,fun j => z (σ j),i⟩
  have hw (i j : Bit) (u v : B) : W (i,u) (j,v) =
      ∑ k,(N*M) (i,u) (k,v) * G k j := by
    unfold W
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  have hh (i) (u v : B) : (P i).line M x u v = W (i,u) (0,v) := by
    rw [hw]
    simp [P,Probe.line,ha]
  have ht (i) (u v : B) : (P i).line M y u v = W (i,u) (1,v) := by
    rw [hw]
    simp [P,Probe.line,hb]
  have h0 : (P 0).line M x = slice W 0 := by ext u v; exact hh _ _ _
  have h1 : (P 1).line M y = slice W 1 := by ext u v; exact ht _ _ _
  refine ⟨P 0,P 1,⟨?_,hz⟩,⟨?_,hz⟩,?_,?_⟩
  · rw [h0]; exact diagonal_adapted Fin.val_injective hd ho _
  · rw [h1]; exact diagonal_adapted Fin.val_injective hd ho _
  · ext u v
    rw [hh]
    by_contra hn
    exact (by decide : ¬ (1:Bit).val ≤ (0:Bit).val) (outer (ho _ _ hn))
  rw [Law.prod_mean,Law.mean,Fin.sum_univ_two] at hσ
  exact hσ

#print axioms pivot
end
end SmithMixed.Flag.Joint.Skew
