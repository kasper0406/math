import SmithSkewPivot

/-! Free probes allow any intermediate mixing weight. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section

variable {K B : Type} [Field K] [Fintype B] [DecidableEq B]
    {p : Law Bit} {q : Law B} {x y : Bit → K}
    {M : Matrix (Bit × B) (Bit × B) K} {z : Bit × B → ℝ}

theorem flexible (hm : Adapted (p.prod q) M) (h : Good p x y) (z : Bit × B → ℝ)
    (a : ℝ) (hl : p.w 0 ≤ a) (hu : a ≤ p.w 1) (hr : p.w 0 < a → Good p y x) :
    ∃ P Q : Probe B K, Works M z q x P ∧ Works M z q y Q ∧
      a * P.fee q + (1-a) * Q.fee q ≤ (p.prod q).mean z := by
  obtain ⟨P,Q,hp,_,hq,he⟩ := split hm h z
  have ht : p.w 0 + p.w 1 = 1 := by simpa only [Fin.sum_univ_two] using p.total
  rcases hl.eq_or_lt with rfl|hs
  · rw [show 1 - p.w 0 = p.w 1 by linarith]
    exact ⟨P,Q,hp,hq,he⟩
  obtain ⟨R,S,hr',_,hs',hf⟩ := split hm (hr hs) z
  let U := if P.fee q ≤ S.fee q then P else S
  let V := if Q.fee q ≤ R.fee q then Q else R
  have hU : U.fee q = min (P.fee q) (S.fee q) := by
    unfold U; split <;> simp [min_def, *]
  have hV : V.fee q = min (Q.fee q) (R.fee q) := by
    unfold V; split <;> simp [min_def, *]
  refine ⟨U,V,by unfold U; split <;> assumption,by unfold V; split <;> assumption,?_⟩
  rcases le_total (U.fee q) (V.fee q) with h1|h1
  · refine le_trans ?_ ((add_le_add
      (mul_le_mul_of_nonneg_left (hU.le.trans (min_le_left _ _)) (p.nn 0))
      (mul_le_mul_of_nonneg_left (hV.le.trans (min_le_left _ _)) (p.nn 1))).trans he)
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1),
      congrArg (fun z => z * V.fee q) ht]
  refine le_trans ?_ ((add_le_add
    (mul_le_mul_of_nonneg_left (hV.le.trans (min_le_right _ _)) (p.nn 0))
    (mul_le_mul_of_nonneg_left (hU.le.trans (min_le_right _ _)) (p.nn 1))).trans hf)
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1),
    congrArg (fun z => z * V.fee q) ht]

#print axioms flexible
end
end SmithMixed.Flag.Joint.Skew
