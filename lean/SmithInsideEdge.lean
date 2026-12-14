import SmithInsideFlip

/-! A dual bound for one directed pair embedded in an arbitrary binary family. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit} [Fintype I]
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ} {b : ℝ}

set_option maxHeartbeats 600000 in
theorem edge (hj : o ≠ j) (hw : Stable (panel o j c) r r)
    (he : Separated r (q o)) (hq : ∀ i, 0 < (q o).w i)
    (hord : r.w 0 ≤ r.w 1) (hr : 0 < r.w 0)
    (hs : Balanced s d q)
    (hM : ∀ l, (M l).det ≠ 0 ∧ ∀ i j,M l i j ≠ 0 →
      Bridge.key Fin.val (q l) i ≤ Bridge.key Fin.val (q l) j)
    (hb : ∀ e, union ((grid (fun _ : L => Bit)).prod s) (times c d) M e ≠ 0 →
      b ≤ ∑ l,z l (e l)) :
    b ≤ (r.prod (q o)).mean (z o) + (r.prod (q j)).mean (z j) +
      ∑ i ∈ rest o j, (q i).mean (fun y => z i (1,y)) := by
  obtain ⟨f,hi,hu⟩ := refine_order (q o).w
  obtain ⟨A,σ,hσ,hz,hd,ho⟩ := arbitrary_split (adapted (hM o).1 (hM o).2 he)
    (z o) (flipKey f Fin.val)
  let N := Function.update (fun l => (1 : Matrix (Bit × B l) (Bit × B l) K)) o A
  let w := Function.update z o (fun i => z o (σ i))
  have hN (l) (i j : Bit × B l) (hn : N l i j ≠ 0) : z l j ≤ w l i := by
    by_cases h : l=o
    · subst l
      simpa only [w,Function.update_self] using hz i j (by
        simpa only [N,Function.update_self] using hn)
    have hij : i=j := by by_contra hn'; simp [N,h,hn'] at hn
    simp [w,h,hij]
  have hA (l) : (N l*M l).det ≠ 0 := by
    by_cases h : l=o
    · subst l; simpa [N] using hd
    simpa [N,h] using (hM l).1
  have hO (i j) (h : (N o*M o) i j ≠ 0) : flipKey f Fin.val i ≤ flipKey f Fin.val j :=
    ho _ _ (by simpa [N] using h)
  have hL (l : L) (hl : l ≠ o) (i j : Bit × B l) (h : (N l*M l) i j ≠ 0) :
      Bridge.key Fin.val (q l) i ≤ Bridge.key Fin.val (q l) j :=
    (hM l).2 _ _ (by simpa [N,hl] using h)
  have hB (e) (hn : union ((grid (fun _ : L => Bit)).prod s) (times c d)
      (fun l => N l*M l) e ≠ 0) : b ≤ ∑ l,w l (e l) := by
    obtain ⟨k,hk⟩ := active.mp hn
    exact test_change (c:=times c d k) (fun u hu => hb u (active.mpr ⟨k,hu⟩)) hN _ hk
  have hp (i) : 0 < r.w i := by fin_cases i; exact hr; exact hr.trans_le hord
  have h' := test_section (M := fun l => N l*M l) hj (realized hw)
    (fun _ => Fin.val_injective) (compatible hord) (compatible hord) hp hq hs hi hu hA hO hL hB
  have hW : (r.prod (q o)).mean (w o) ≤ (r.prod (q o)).mean (z o) := by
    simpa [w] using hσ
  have H (l : L) (hl : l ≠ o) : w l = z l := by simp [w,hl]
  rw [H j hj.symm,sum_congr rfl (g:=fun i => (q i).mean (fun y => z i (1,y)))
    (fun i hh => by rw [H i (mem_erase.mp (mem_erase.mp hh).2).1])] at h'
  exact h'.trans (add_le_add_left (add_le_add_left hW _) _)

#print axioms edge
end
end SmithMixed.Flag.Joint.Inside
