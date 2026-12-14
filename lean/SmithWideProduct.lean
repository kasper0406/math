import SmithWideMean

/-! A single elimination at the center serves every two-leg section. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

def panel (o j : L) (c : I → (L → Bit) → K) (i : I) :=
  Bridge.flat o j (grid (fun _ : L => Bit)) (cut o j (grid _) (c i) (fun _ => 1))

def PairsAt (c : I → (L → Bit) → K) (o : L) (r : Law Bit) :=
  ∀ j, o ≠ j → Stable (panel o j c) r r

omit [Fintype L] [DecidableEq L] in
theorem compatible {r : Law Bit} (ho : r.w 0 ≤ r.w 1) : Compatible Fin.val r := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | decide | exact (lt_irrefl _ h).elim | exact (h.not_ge ho).elim

variable [Fintype I]

theorem realize (hp : PairsAt c o (p o)) (hj : o ≠ j) :
    Realizes o j (grid (fun _ : L => Bit)) c (fun _ => Fin.val) (fun _ => 1) (p o) (p o) := by
  classical
  let w (a i : I) := if a = i then (1:K) else 0
  refine ⟨I,inferInstance,w,?_,?_⟩
  · intro a e _ h l hl
    have := h l hl
    change (1:Bit).val ≤ (e l).val at this
    change e l = (1:Bit)
    unfold Bit at *
    omega
  have he (a) : mix c (w a) = c a := by ext x; simp [w,mix,ite_mul]
  simp only [sectionMatrix,he]
  exact hp j hj

set_option maxHeartbeats 600000 in
theorem product (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : ∀ i, 0 < (p o).w i) (ha : PairsAt c o (p o))
    (hq : ∀ i, 0 < (q o).w i) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  obtain ⟨f,hi,hu⟩ := refine_order (q o).w
  let g := fun i => Bridge.key (Fin.val : Bit → ℕ) (q i)
  let G := Function.update g o (flipKey f Fin.val)
  apply of_order G
  intro W hW
  have hl (i j) (he : W o i j ≠ 0) : flipKey f Fin.val i ≤ flipKey f Fin.val j := by
    simpa only [G,Function.update_self] using (hW o).2 i j he
  have hr (m : L) (hn : m ≠ o) (i j) (he : W m i j ≠ 0) :
      Bridge.key Fin.val (q m) i ≤ Bridge.key Fin.val (q m) j := by
    simpa only [g,G,Function.update_of_ne hn] using (hW m).2 i j he
  apply carries_iff.mpr
  intro z b hb
  simp only [paired,Law.prod_mean]
  refine mean ht (hp 0) _ ?_
  intro j hj
  have hh := test_section (M := W) hj (realize ha hj) (fun _ => Fin.val_injective)
    (compatible ho) (compatible ho) hp hq hs hi hu (fun i => (hW i).1) hl hr hb
  simpa only [Law.prod_mean] using hh

#print axioms realize
#print axioms product
end
end SmithMixed.Flag.Joint.Wide
