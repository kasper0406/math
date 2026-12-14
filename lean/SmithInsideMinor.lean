import SmithInsideGraphTree

/-! Every two-leg section of a rank-two sum has a factored determinant. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

theorem entry (hj : o ≠ j) (u v : Bit) :
    panel o j (pair x y) () u v =
      x o u * x j v * (∏ k ∈ rest o j, x k 1) +
      y o u * y j v * (∏ k ∈ rest o j, y k 1) := by
  let e := Function.update (Function.update (fun _ : L => (1:Bit)) o u) j v
  have he (k) (hk : k ∈ rest o j) : e k = 1 := by
    simp [e,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  have ho : e o = u := by simp [e,hj]
  have hv : e j = v := by simp [e]
  have hs := record (c:=pair x y) hj (fun _ => 1) (fun _ _ => rfl) he ()
  rw [expansion,ho,hv] at hs
  have hprod (w : L → Bit → K) : ∏ l, ((1 : Mat K) *ᵥ w l) (e l) =
      w o u * w j v * (∏ k ∈ rest o j, w k 1) := by
    simp only [one_mulVec]
    rw [prod_rest hj (fun i => w i (e i)),ho,hv]
    exact congrArg (_ * ·) (prod_congr rfl fun k hk => by rw [he k hk])
  rw [hprod x,hprod y] at hs
  simpa [value,Matrix.one_apply] using hs

theorem determinant (hj : o ≠ j) :
    (Square (panel o j (pair x y) (K:=K)) ()).det =
      (x o 0 * y o 1 - x o 1 * y o 0) * (x j 0 * y j 1 - x j 1 * y j 0) *
        (∏ k ∈ rest o j, x k 1) * (∏ k ∈ rest o j, y k 1) := by
  simp only [det_fin_two,Square,of_apply,entry hj]
  ring

theorem minor (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hx : ∀ l, x l 1 ≠ 0) (hy : ∀ l, y l 1 ≠ 0)
    (hj : o ≠ j) : (Square (panel o j (pair x y)) ()).det ≠ 0 := by
  rw [determinant hj]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (independent h o (hp o)) (independent h j (hp j)))
    (prod_ne_zero_iff.mpr fun k _ => hx k)) (prod_ne_zero_iff.mpr fun k _ => hy k)

#print axioms determinant
#print axioms minor
end
end SmithMixed.Flag.Joint.Inside
