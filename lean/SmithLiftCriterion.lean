import SmithLiftOne
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Two single-degree inputs for one-family detection. The first is
the matrix form of a lifted invariant. The second requires only the
ordinary homogeneous polynomial in characteristic zero. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset Matrix
noncomputable section

section Matrix
variable {K L : Type} [Field K] {A : L → Type} {m : ℕ}

abbrev Mat (K : Type) (m : ℕ) := Matrix (Fin m) (Fin m) K

def inner (U : (Mat K m)ˣ) : Mat K m →ₐ[K] Mat K m where
  toFun X := U.val * X * U.inv
  map_zero' := by simp
  map_one' := by simp
  map_add' X Y := by rw [mul_add,add_mul]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.inv,U.inv_val,one_mul]
  commutes' z := by
    rw [← Algebra.commutes z U.val,Matrix.mul_assoc,U.val_inv,mul_one]

theorem trace_inner (U : (Mat K m)ˣ) (X : Mat K m) :
    (inner U X).trace = X.trace := by
  change (U.val * X * U.inv).trace = _
  rw [trace_mul_cycle,U.inv_val,one_mul]

def matrixChanges (S : ∀ l, A l → A l → (Mat K m)ˣ)
    (D : ∀ l, A l → A l → K → (Mat K m)ˣ) : Changes K (Mat K m) A where
  α l i j := inner (S l i j)
  β l i j z := inner (D l i j z)
  read := Matrix.traceLinearMap _ _ _
  read_α _ _ _ _ := trace_inner _ _
  read_β _ _ _ _ _ := trace_inner _ _

end Matrix

variable {K L I E : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype I] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

/-- There is one nonzero normalized matrix block and a compatible
boundary form with nonzero trace on some endpoint. It suffices to
specify the changes on generators. -/
def MatrixBlock (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) :=
  ∃ (m n : ℕ) (f : ∀ l, A l → ℕ) (a : L → ℕ) (G : Grid a A → Mat K m)
    (S : ∀ l, A l → A l → (Mat K m)ˣ) (D : ∀ l, A l → A l → K → (Mat K m)ˣ),
    0 < n ∧ (∀ l, Function.Injective (f l)) ∧ Realizes (matrixChanges S D) f t c p n 1 ∧
      Cov (matrixChanges S D) f (fun _ _ => 0) G ∧ ∃ u, (G u).trace ≠ 0

def PolynomialBlock (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) :=
  ∃ (n : ℕ) (f d : ∀ l, A l → ℕ) (P : (Atoms I A → K) → K),
    0 < n ∧ (∀ l, Function.Injective (f l)) ∧
    (∀ l i, (d l i : ℝ) = n * (p l).w i) ∧ Semi n f d P ∧ P (input t c) ≠ 0

theorem MatrixBlock.lift (h : MatrixBlock t c p) : Lift t c p := by
  obtain ⟨_,_,_,_,_,_,_,hn,hf,hr,hg,hx⟩ := h
  exact hr.one_lift hn hf hg hx

theorem PolynomialBlock.rows [CharZero K] (h : PolynomialBlock t c p) :
    SparseRows t c p := by
  obtain ⟨_,_,_,_,hn,hf,hd,hp,he⟩ := h
  exact hp.rows hn hf hd he

def RationalMatrix (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → MatrixBlock t c p

def RationalPolynomial (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → PolynomialBlock t c p

theorem RationalMatrix.rows [Infinite K] (h : RationalMatrix K L) : RationalRows K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).lift.rows

theorem RationalPolynomial.rows [CharZero K] (h : RationalPolynomial K L) : RationalRows K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).rows

#print axioms MatrixBlock.lift
#print axioms RationalMatrix.rows
#print axioms RationalPolynomial.rows
end
end SmithMixed.Flag.Joint.Highest
