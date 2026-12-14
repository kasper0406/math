import SmithWitnessDiagonal

/-! Composition of blocks with coefficients in a possibly noncommutative
algebra. The transformation laws need only be tested on single legs. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

section Words
variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [Ring R] [Algebra K R]
    {n m : ℕ}

def fstW (x : Word (n+m) D) : Word n D := fun i => x (i.castAdd m)
def sndW (x : Word (n+m) D) : Word m D := fun i => x (i.natAdd n)

omit [Fintype D] [DecidableEq D] in
@[simp] theorem fstW_append (x : Word n D) (y : Word m D) :
    fstW (Fin.append x y) = x := by ext; simp [fstW]

omit [Fintype D] [DecidableEq D] in
@[simp] theorem sndW_append (x : Word n D) (y : Word m D) :
    sndW (Fin.append x y) = y := by ext; simp [sndW]

omit [Fintype D] in
theorem places_split (x : Word (n+m) D) (i : D) :
    (places x i).card = (places (fstW x) i).card + (places (sndW x) i).card := by
  simp only [places,card_filter]
  rw [Fin.sum_univ_add]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem raise_append (i j : D) (x : Word (n+m) D) (y : Word n D) (z : Word m D) :
    Raise i j x (Fin.append y z) ↔ Raise i j (fstW x) y ∧ Raise i j (sndW x) z := by
  constructor
  · intro h
    exact ⟨fun a => by simpa [fstW] using h (a.castAdd m),
      fun a => by simpa [sndW] using h (a.natAdd n)⟩
  rintro ⟨h,h'⟩ a
  induction a using Fin.addCases with
  | left a => simpa [fstW] using h a
  | right a => simpa [sndW] using h' a

open scoped Classical in
def substitute (i j : D) (F : Word n D → R) (x : Word n D) :=
  ∑ y, if Raise i j x y then F y else 0

omit [DecidableEq D] in
theorem substitute_mul (i j : D) (F : Word n D → R) (G : Word m D → R)
    (x : Word (n+m) D) :
    substitute i j (fun y => F (fstW y) * G (sndW y)) x =
      substitute i j F (fstW x) * substitute i j G (sndW x) := by
  classical
  unfold substitute
  rw [← Equiv.sum_comp (Fin.appendEquiv n m),Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,raise_append,fstW_append,sndW_append]
  split_ifs <;> simp_all

omit [Fintype D] in
theorem diagonal_mul {i j : D} {z : K} {x : Word (n+m) D} {F G : R}
    {d b : D → ℕ} (C : R →ₐ[K] R)
    (hf : z^((places (fstW x) i).card + d j) • F =
          z^((places (fstW x) j).card + d i) • C F)
    (hg : z^((places (sndW x) i).card + b j) • G =
          z^((places (sndW x) j).card + b i) • C G) :
    z^((places x i).card + (d j + b j)) • (F * G) =
      z^((places x j).card + (d i + b i)) • C (F * G) := by
  have he := congrArg₂ (· * ·) hf hg
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    ← pow_add,← pow_add] at he
  rw [places_split,places_split x j,add_add_add_comm,
    add_add_add_comm (places (fstW x) j).card,map_mul]
  exact he

end Words
section Grids

variable {L K R : Type} [Field K] [Ring R] [Algebra K R]
    {A : L → Type} [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {n m : L → ℕ}

def front (x : Grid (fun l => n l+m l) A) : Grid n A := fun l => fstW (x l)
def back (x : Grid (fun l => n l+m l) A) : Grid m A := fun l => sndW (x l)
def splice (F : Grid n A → R) (G : Grid m A → R) (x : Grid (fun l => n l+m l) A) :=
  F (front x) * G (back x)

omit [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] in
theorem splice_update (F : Grid n A → R) (G : Grid m A → R)
    (x : Grid (fun l => n l+m l) A) (l : L) (y : Word (n l+m l) (A l)) :
    splice F G (Function.update x l y) =
      F (Function.update (front x) l (fstW y)) * G (Function.update (back x) l (sndW y)) := by
  unfold splice
  congr 2
  · funext i
    by_cases h : i = l
    · subst i; simp [front]
    simp [front,h]
  · funext i
    by_cases h : i = l
    · subst i; simp [back]
    simp [back,h]

structure Changes (K : Type) [Field K] (R : Type) [Ring R] [Algebra K R] (A : L → Type) where
  α : ∀ l, A l → A l → R →ₐ[K] R
  β : ∀ l, A l → A l → K → R →ₐ[K] R
  read : R →ₗ[K] K
  read_α : ∀ l i j v, read (α l i j v) = read v
  read_β : ∀ l i j z v, read (β l i j z v) = read v

structure Cov (C : Changes K R A) (f d : ∀ l, A l → ℕ) (F : Grid n A → R) : Prop where
  diag : ∀ l (x : Grid n A) (y : Word (n l) (A l)) (i j : A l) (z : K), z ≠ 0 →
    z^((places y i).card + d l j) • F (Function.update x l y) =
      z^((places y j).card + d l i) • C.β l i j z (F (Function.update x l y))
  unit : ∀ l (x : Grid n A) (i j : A l), f l i < f l j → ∀ y,
    substitute i j (fun u => F (Function.update x l u)) y =
      C.α l i j (F (Function.update x l y))

theorem Cov.splice {C : Changes K R A} {f d b : ∀ l, A l → ℕ}
    {F : Grid n A → R} {G : Grid m A → R}
    (hF : Cov C f d F) (hG : Cov C f b G) :
    Cov C f (fun l i => d l i + b l i) (splice F G) := by
  constructor
  · intro l x y i j z hz
    simp only [splice_update]
    exact diagonal_mul (x := y) _ (hF.diag l (front x) _ i j z hz) (hG.diag l (back x) _ i j z hz)
  intro l x i j hij y
  simp only [splice_update,map_mul]
  refine (substitute_mul i j (fun u => F (Function.update (front x) l u))
    (fun u => G (Function.update (back x) l u)) y).trans ?_
  rw [hF.unit _ _ _ _ hij,hG.unit _ _ _ _ hij]

#print axioms Cov.splice
end Grids
end
end SmithMixed.Flag.Joint.Highest
