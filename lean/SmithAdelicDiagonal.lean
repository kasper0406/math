import SmithAdelicInf
import Mathlib.Data.Fin.Tuple.Sort

/-! A common presentation with independently chosen diagonal weights at
each place gives actual comparison data by the coefficient product formula. -/
namespace SmithGauge.Adelic
open Finset SmithVariation
open scoped NNReal
noncomputable section

variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q)
    (w : E → ℝ) (F : (∀ x,Q x) → K)

variable (y : Ω → Scores r)

def totalScore : Scores r := fun h j => ∑ v, μ v * y v h j

omit [Fintype E] [DecidableEq E] in
theorem sorted (e : E) :
    ∃ (L : ℕ → ℝ) (X : Ω → ℕ → ℝ), ListOf r (totalScore μ r y) e L ∧
      Prefix (r e) μ X L ∧ ∀ v, ListOf r (y v) e (X v) := by
  let f := fun j : Fin (r e) => totalScore μ r y (e,false) j + totalScore μ r y (e,true) j
  let σ := Tuple.sort (fun j => -f j)
  let X := fun v (i : ℕ) => if h : i < r e then
    y v (e,false) (σ ⟨i,h⟩) + y v (e,true) (σ ⟨i,h⟩) else 0
  let L := fun i => ∑ v, μ v * X v i
  have he (j : Fin (r e)) : L j.val = f (σ j) := by
    simp only [L,X,dite_eq_left j.isLt,Fin.eta,mul_add,sum_add_distrib,f,totalScore]
  refine ⟨L,X,⟨σ,he⟩,⟨?_,?_⟩,fun v => ⟨σ,fun j => ?_⟩⟩
  · intro i hi
    rw [he ⟨i+1,hi⟩,he ⟨i,by omega⟩]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -f j)
      (show (⟨i,by omega⟩ : Fin (r e)) ≤ ⟨i+1,hi⟩ from Nat.le_succ i))
  · intro k _
    unfold L
    rw [sum_comm]
    simp only [mul_sum,le_refl]
  · simp only [X,dite_eq_left j.isLt,Fin.eta]

variable (l : ℝ) (A : V → Ω → ℝ) (b : Ω → K → ℝ)

/-- Only the nonzero entries of the displayed presentation need a product formula.
Omitted integral finite places give the allowed inequality. -/
def LocalCover (v : Ω) (a : V → ℝ) (d : Scores r) :=
  ∀ i j, T i j ≠ 0 → b v (T i j) ≤ a i + ∑ h : Ends owner i, d h.val (j.2 h)

def localBill (l : ℝ) (a : V → ℝ) (d : Scores r) :=
  l*(∑ i, a i) + ∑ e, partitionFee (w e) (reweight r l d (e,false)) (reweight r l d (e,true))

omit [∀ x,Fintype (Q x)] in
theorem diagonal (hμ : ∀ v, 0 ≤ μ v) (he : evaluate owner r T 1 = F)
    (hp : ∀ i j, T i j ≠ 0 → 0 ≤ ∑ v, μ v * b v (T i j))
    (ha : ∀ v, LocalCover owner r T b v (fun i => A i v) (y v)) :
    Admits μ owner w F l (fun v => localBill r w l (fun i => A i v) (y v)) := by
  choose L X ho hx hu using sorted μ r y
  refine ⟨r,T,totalScore μ r y,fun i => -(∑ v, μ v * A i v),A,X,L,he,?_,
    fun i => (neg_neg _).le,ho,hx,?_⟩
  · intro i j hij
    have hh := (hp i j hij).trans (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (ha v i j hij) (hμ v))
    rw [neg_le_iff_add_nonneg]
    unfold totalScore
    rw [sum_comm]
    simpa only [mul_add,sum_add_distrib,mul_sum,add_comm] using hh
  · intro v
    unfold invoice localBill
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun e _ => read_list r w (y v) e (X e v) (hu e v) l

#print axioms diagonal

def diagonalSet (v : Ω) : Set ℝ :=
  {u | ∃ (a : V → ℝ) (d : Scores r), LocalCover owner r T b v a d ∧
    localBill r w l a d = u}

omit [Fintype Ω] in
theorem diagonal_nonempty (v : Ω) : (diagonalSet owner r T w l b v).Nonempty := by
  let a := fun i => ∑ j, |b v (T i j)|
  refine ⟨_,a,0,?_,rfl⟩
  intro i j _
  simp only [Pi.zero_apply,sum_const_zero,add_zero]
  exact (le_abs_self _).trans (single_le_sum (f:=fun h => |b v (T i h)|)
    (fun h _ => abs_nonneg _) (mem_univ j))

/-- The diagonal parameters vary independently at every place.
Only the underlying coefficient presentation is shared. -/
theorem diagonal_infima (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) (i : ∀ x,Q x) (hi : F i ≠ 0)
    (he : evaluate owner r T 1 = F)
    (hp : ∀ i j, T i j ≠ 0 → 0 ≤ ∑ v, μ v * b v (T i j))
    {H : ℝ} (hH : H ∈ lowerBounds (supportValues owner w F)) :
    0 ≤ ∑ v, μ v * (sInf (diagonalSet owner r T w l b v) - H) := by
  apply infima μ owner w F l hμ hs hw hl i hi hH _ (diagonal_nonempty owner r T w l b)
  intro Y hy
  choose a d ha hd using (show ∀ v, ∃ a d, LocalCover owner r T b v a d ∧
    localBill r w l a d = Y v from hy)
  rw [← funext hd]
  exact diagonal μ owner r T w F d l (fun x v => a v x) b hμ he hp ha

#print axioms diagonal_infima

end
end SmithGauge.Adelic
