import SmithSkewCover

/-! A rank-one summand can be read on an arbitrary partner if
at least one leg eliminates the competing summand. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}

def word (x : L → Bit → K) (e : L → Bit) := ∏ l, x l (e l)
def pair (x y : L → Bit → K) (_ : Unit) (e : L → Bit) := word x e + word y e

variable (P : ∀ l, Probe (B l) K)

omit [∀ l, DecidableEq (B l)] in
theorem read (w : L → Bit → K) (j : J) (e : ∀ l,B l) :
    act ((grid (fun _ : L => Bit)).prod s) (fun u => word w u.1 * d j u.2)
      (fun l => (P l).N * M l) (fun l => ((P l).i,e l)) =
    act s (d j) (fun l => (P l).line (M l) (w l)) e := by
  simp only [act,Fintype.sum_prod_type,Chart.prod,grid,word,Probe.line,of_apply,
    Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [∀ l, DecidableEq (B l)] in
theorem isolated (h : ∃ l, (P l).line (M l) (y l) = 0) (j : J) (e : ∀ l,B l) :
    act ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d ((),j))
      (fun l => (P l).N * M l) (fun l => ((P l).i,e l)) =
    act s (d j) (fun l => (P l).line (M l) (x l)) e := by
  obtain ⟨l,hl⟩ := h
  have hh : act s (d j) (fun l => (P l).line (M l) (y l)) e = 0 := by
    refine sum_eq_zero fun f _ => ?_
    rw [prod_eq_zero (mem_univ l) (by simp [hl]),mul_zero]
  rw [← add_zero (act s _ _ _),← hh,← read P x,← read P y]
  simp only [act,times,pair,add_mul,sum_add_distrib]

theorem fee (hw : ∀ l, Works (M l) (z l) (q l) (x l) (P l))
    (h : ∃ l, (P l).line (M l) (y l) = 0)
    (hs : Balanced s d q) {b : ℝ}
    (hb : ∀ e, union ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) M e ≠ 0 →
      b ≤ ∑ l,z l (e l)) :
    b ≤ ∑ l, (P l).fee (q l) := by
  have ht := hs (fun l => (P l).line (M l) (x l)) (fun l => (hw l).1)
  apply ht.test (fun l i => (P l).f ((P l).i,i))
  intro e he
  obtain ⟨j,hj⟩ := active.mp he
  exact test_change (c:=times (pair x y) d ((),j))
    (fun u hu => hb u (active.mpr ⟨((),j),hu⟩))
    (fun l => (hw l).2) _ ((isolated P h j e).trans_ne hj)

#print axioms read
#print axioms isolated
#print axioms fee
end
end SmithMixed.Flag.Joint.Skew
