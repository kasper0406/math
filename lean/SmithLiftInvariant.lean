import SmithLiftCoordinates

/-! A homogeneous polynomial semi-invariant nonzero on the input
suffices whenever its degree has nonzero factorial in the field. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L I E D : Type} [Field K] [DecidableEq D] [Fintype D]
    {A : L → Type} {n : ℕ}

def shearEntry (K : Type) [Field K] (i j k h : D) : K :=
  if k = h ∨ (h = i ∧ k = j) then 1 else 0

def scaleEntry (i : D) (z : K) (k h : D) : K :=
  if k = h then (if h = i then z else 1) else 0

omit [Fintype D] in
theorem prod_scale (i : D) (z : K) (y x : Word n D) :
    ∏ k, scaleEntry i z (y k) (x k) =
      if y = x then z^(places x i).card else 0 := by
  by_cases h : y = x
  · subst y
    simp only [scaleEntry,ite_true,places,← prod_filter,prod_const]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ k) (by simp [scaleEntry,hk])

variable [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {P : (Atoms I A → K) → K} {f d : ∀ l, A l → ℕ}

theorem Degree.shear (hp : Degree n P) (l : L) (i k : A l)
    (h : ∀ v, P (move l (shearEntry K i k) v) = P v)
    (j : Word n I) (x : Regular n A) (u : Word n (A l)) :
    Highest.shear i k (fun y => coefficients n P j (Function.update x l y)) u =
      coefficients n P j (Function.update x l u) := by
  classical
  have he := hp.change l (shearEntry K i k) 1 (by simpa) j (Function.update x l u)
  simp only [Function.update_self,Function.update_idem,one_mul,shearEntry,Fintype.prod_boole,
    ite_mul,one_mul,zero_mul] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun y _ => ?_
  unfold Raise
  split <;> simp_all only

theorem Degree.content [Infinite K] (hp : Degree n P) (l : L)
    (h : ∀ i (z : K), z ≠ 0 → ∀ v, P (move l (scaleEntry i z) v) = z^(d l i) * P v)
    (j : Word n I) (x : Regular n A) (hx : coefficients n P j x ≠ 0) :
    Content (d l) (x l) := by
  intro i
  apply powers (K := K)
  intro z hz
  have he := hp.change l (scaleEntry i z) _ (h i z hz) j x
  simp only [prod_scale,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,Function.update_eq_self] at he
  exact mul_right_cancel₀ hx he

/-- Only one-slot generator tests on the original coordinate tensor are
required. Each weight is the exponent of the corresponding row scaling. -/
structure Semi (n : ℕ) (f d : ∀ l, A l → ℕ) (P : (Atoms I A → K) → K) : Prop where
  degree : Degree n P
  unit : ∀ l i j, f l i < f l j → ∀ v, P (move l (shearEntry K i j) v) = P v
  scale : ∀ l i (z : K), z ≠ 0 → ∀ v, P (move l (scaleEntry i z) v) = z^(d l i) * P v

theorem Semi.relations [Infinite K] (hp : Semi n f d P) (j : Word n I) :
    JointRelations f d (coefficients n P j) := by
  intro l x
  apply Fixed.relations
  constructor
  · intro y hy
    simpa using hp.degree.content (d := d) l (hp.scale l) j (Function.update x l y) hy
  exact fun i k hi => hp.degree.shear l i k (hp.unit l i k hi) j x

variable [Fintype L] [Fintype I] [Fintype E] {t : Chart E A} {c : I → E → K}
    {p : ∀ l, Law (A l)}

theorem Semi.lift [Infinite K] (hp : Semi n f d P) (hn : 0 < n)
    (hfac : (n.factorial : K) ≠ 0) (hf : ∀ l, Function.Injective (f l))
    (hd : ∀ l i, (d l i : ℝ) = n * (p l).w i) (he : P (input t c) ≠ 0) :
    Lift t c p := by
  apply lift_of_one hn hf hd hp.relations
  rw [hp.degree.contract_coefficients]
  exact mul_ne_zero hfac he

theorem Semi.rows [CharZero K] (hp : Semi n f d P) (hn : 0 < n)
    (hf : ∀ l, Function.Injective (f l))
    (hd : ∀ l i, (d l i : ℝ) = n * (p l).w i) (he : P (input t c) ≠ 0) :
    SparseRows t c p := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact (hp.lift hn (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hf hd he).rows

#print axioms Semi.relations
#print axioms Semi.lift
#print axioms Semi.rows
end
end SmithMixed.Flag.Joint.Highest
