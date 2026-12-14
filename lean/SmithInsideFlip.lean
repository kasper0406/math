import SmithInsideMean

/-! A section can use either endpoint to reverse the elimination order
provided that the two blocks at that endpoint are separated. -/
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

def Separated {A : Type} [Fintype A] (r : Law Bit) (t : Law A) :=
  ∀ i j, r.w 0 * t.w i ≤ r.w 1 * t.w j

theorem adapted {A : Type} [Fintype A] [DecidableEq A] {t : Law A}
    {N : Matrix (Bit × A) (Bit × A) K} (hd : N.det ≠ 0)
    (ht : ∀ i j, N i j ≠ 0 → Bridge.key Fin.val t i ≤ Bridge.key Fin.val t j)
    (h : Separated r t) : Adapted (r.prod t) N := by
  refine ⟨hd,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  by_cases hij : i=j
  · subst j
    exact mul_le_mul_of_nonneg_left ((diagonal_adapted Fin.val_injective hd ht i).2 u v he)
      (r.nn i)
  have hlo : i.val ≤ j.val := outer (ht _ _ he)
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h u v | exact (Nat.not_succ_le_zero _ hlo).elim

theorem realized (hp : Stable (panel o j c) r r) :
    Realizes o j (grid (fun _ : L => Bit)) c (fun _ => Fin.val) (fun _ => 1) r r := by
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
  exact hp


#print axioms adapted
#print axioms realized
end
end SmithMixed.Flag.Joint.Inside
