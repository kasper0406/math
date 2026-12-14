import SmithLiftHomogeneous

/-! Polarization in tensor coordinates, with arbitrary passive labels.
The input chart may list several summands at the same coordinate. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L I E : Type} [Field K] {A : L → Type} {n : ℕ}

abbrev Atoms (I : Type) (A : L → Type) := I × (∀ l, A l)

open scoped Classical in
def atom (K : Type) [Field K] (x : Atoms I A) : Atoms I A → K :=
  fun y => if y = x then 1 else 0

def input [Fintype I] [Fintype E] (t : Chart E A) (c : I → E → K) : Atoms I A → K :=
  fun y => ∑ j, ∑ e, c j e * atom K (j,fun l => t.ix l e) y

def dots (j : Word n I) (x : Regular n A) (b : Fin n) : Atoms I A := (j b,fun l => x l b)

def coefficients (n : ℕ) (P : (Atoms I A → K) → K) : ArrayForm I n A K :=
  fun j x => polar P (fun b => atom K (dots j x b))

variable {P : (Atoms I A → K) → K}

theorem Degree.contract_coefficients [Fintype I] [Fintype E] (hp : Degree n P)
    (t : Chart E A) (c : I → E → K) :
    contract t c (coefficients n P) = (n.factorial : K) * P (input t c) := by
  rw [← hp.diagonal]
  have hi := hp.expand (fun (_ : Fin n) (_ : I) => 1)
    (fun _ j y => ∑ e, c j e * atom K (j,fun l => t.ix l e) y)
  simp only [one_mul,prod_const_one] at hi
  unfold input
  rw [hi]
  refine sum_congr rfl fun j _ => ?_
  exact (hp.expand (fun b e => c (j b) e)
    (fun b e => atom K (j b,fun l => t.ix l e))).symm

variable [DecidableEq L] [∀ l, Fintype (A l)]

def move (l : L) (M : A l → A l → K) (v : Atoms I A → K) (z : Atoms I A) :=
  ∑ i, M (z.2 l) i * v (z.1,Function.update z.2 l i)

theorem move_blend (l : L) (M : A l → A l → K)
    (y : Fin n → Atoms I A → K) (b : Fin n → Bool) :
    move l M (blend y b) = blend (fun k => move l M (y k)) b := by
  funext z
  simp only [move,blend,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem move_atom (l : L) (M : A l → A l → K) (x z : Atoms I A) :
    move l M (atom K x) z = ∑ i, M i (x.2 l) * atom K (x.1,Function.update x.2 l i) z := by
  classical
  unfold move
  rw [sum_eq_single (x.2 l),sum_eq_single (z.2 l)]
  · have hh : (z.1,Function.update z.2 l (x.2 l)) = x ↔
        z = (x.1,Function.update x.2 l (z.2 l)) := by
      constructor
      · intro he
        have h := congrArg (fun y : Atoms I A => (y.1,Function.update y.2 l (z.2 l))) he
        simpa using h
      · intro he
        have h := congrArg (fun y : Atoms I A => (y.1,Function.update y.2 l (x.2 l))) he
        simpa using h
    simp only [atom,hh]
  · intro i _ hi
    have hh : z ≠ (x.1,Function.update x.2 l i) := fun h =>
      hi (by simpa using (congrArg (fun y : Atoms I A => y.2 l) h.symm))
    simp [atom,hh]
  · simp
  · intro i _ hi
    have hh : (z.1,Function.update z.2 l i) ≠ x := fun h =>
      hi (by simpa using (congrArg (fun y : Atoms I A => y.2 l) h))
    simp [atom,hh]
  · simp

omit [∀ l, Fintype (A l)] in
theorem dots_update (l : L) (j : Word n I) (x : Regular n A)
    (u : Word n (A l)) (b : Fin n) :
    dots j (Function.update x l u) b =
      ((dots j x b).1,Function.update (dots j x b).2 l (u b)) := by
  unfold dots
  congr 1
  funext i
  by_cases h : i = l
  · subst i; simp
  simp [h]

theorem Degree.change (hp : Degree n P) (l : L) (M : A l → A l → K) (a : K)
    (h : ∀ v, P (move l M v) = a * P v) (j : Word n I) (x : Regular n A) :
    ∑ y : Word n (A l), (∏ b, M (y b) (x l b)) * coefficients n P j (Function.update x l y) =
      a * coefficients n P j x := by
  let Z := fun b => atom K (dots j x b)
  have he : polar P (fun b => move l M (Z b)) = a * polar P Z := by
    simp only [polar,← move_blend,h,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine Eq.trans ?_ he
  have hm (b : Fin n) : move l M (Z b) =
      fun z => ∑ i, M i (x l b) * atom K ((dots j x b).1,
        Function.update (dots j x b).2 l i) z := funext (move_atom _ _ _)
  simp only [hm,coefficients,dots_update]
  exact (hp.expand (fun b i => M i (x l b))
    (fun b i => atom K ((dots j x b).1,Function.update (dots j x b).2 l i))).symm

#print axioms Degree.contract_coefficients
#print axioms Degree.change
end
end SmithMixed.Flag.Joint.Highest
