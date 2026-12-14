import SmithWitnessCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A finite row-space test. Once the number of copies, endpoint
coordinates, prescribed content and letter order are fixed, every
constraint row has entries in {0,1}. Only the final evaluation row
depends on the input tensor. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {n : ℕ} {a : L → ℕ} {f w : ∀ l, A l → ℕ}

abbrev Row (K : Type) [Field K] (n : ℕ) (a : L → ℕ) (A : L → Type) :=
  Module.Dual K (Extended n a A → K)

def coordinate (K : Type) [Field K] (x : Extended n a A) : Row K n a A := LinearMap.proj x

open scoped Classical in
def mask (K : Type) [Field K] (l : L) (x : Extended n a A) (i j : A l)
    (z : Word (n+a l) (A l)) (S : Finset (Fin (n+a l))) : Row K n a A :=
  ∑ y ∈ univ.filter (Mix i j z S), coordinate K (Function.update x l y)

omit [Fintype L] [∀ l, DecidableEq (A l)] in
theorem mask_apply (l : L) (x : Extended n a A) (i j : A l)
    (z : Word (n+a l) (A l)) (S : Finset (Fin (n+a l))) (F : Extended n a A → K) :
    mask K l x i j z S F = test i j z S (fun y => F (Function.update x l y)) := by
  classical
  rw [mask,LinearMap.sum_apply,sum_filter]
  rfl

def constraints (K : Type) [Field K] (n : ℕ) (a : L → ℕ) (f w : ∀ l, A l → ℕ) :
    Set (Row K n a A) := fun φ =>
  (∃ (l : L) (x : Extended n a A) (y : Word (n+a l) (A l)),
    ¬ Content (w l) y ∧ φ = coordinate K (Function.update x l y)) ∨
  (∃ (l : L) (x : Extended n a A) (i j : A l)
      (z : Word (n+a l) (A l)) (S : Finset (Fin (n+a l))),
    f l i < f l j ∧ S.card < w l j ∧ φ = mask K l x i j z S)

def rowSpace (K : Type) [Field K] (n : ℕ) (a : L → ℕ) (f w : ∀ l, A l → ℕ) :=
  Submodule.span K (constraints K n a f w)

def evaluationRow (t : Chart E A) (c : I → E → K) (j : Word n I) (u : Grid a A) :
    Row K n a A :=
  ∑ e, tensorCoeff n c j e • coordinate K
    (fun l => Fin.append ((tensorChart n t).ix l e) (u l))

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] in
theorem evaluation_apply (j : Word n I) (u : Grid a A) (F : Extended n a A → K) :
    evaluationRow t c j u F = evaluate t c j u F := by
  rw [evaluationRow,LinearMap.sum_apply]
  rfl

omit [Fintype L] in
theorem annihilator (F : Extended n a A → K) :
    F ∈ (rowSpace K n a f w).dualCoannihilator ↔ JointRelations f w F := by
  change F ∈ ((Submodule.span K (constraints K n a f w)).dualCoannihilator :
    Set (Extended n a A → K)) ↔ _
  rw [Submodule.coe_dualCoannihilator_span]
  constructor
  · intro h l x
    constructor
    · intro y hy
      by_contra hn
      exact hy (h _ (Or.inl ⟨l,x,y,hn,rfl⟩))
    · intro i j hij z S hs
      rw [← mask_apply]
      exact h _ (Or.inr ⟨l,x,i,j,z,S,hij,hs,rfl⟩)
  · intro h φ hh
    rcases hh with ⟨l,x,y,hn,rfl⟩ | ⟨l,x,i,j,z,S,hij,hs,rfl⟩
    · by_contra he
      exact hn ((h l x).content y he)
    · rw [mask_apply]
      exact (h l x).vanish i j hij z S hs

theorem hit_iff (j : Word n I) (u : Grid a A) :
    Hit t c j u f w ↔ evaluationRow t c j u ∉ rowSpace K n a f w := by
  let R := rowSpace K n a f w
  have he : R.dualCoannihilator.dualAnnihilator = R :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  change _ ↔ evaluationRow t c j u ∉ R
  rw [← he,Submodule.mem_dualAnnihilator]
  push Not
  simp only [Hit,R,annihilator,evaluation_apply]

def SparseRows (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ (a : L → ℕ) (f w : ∀ l, A l → ℕ)
    (j : Word n I) (u : Grid a A), Window p B n a f w ∧
      evaluationRow t c j u ∉ rowSpace K n a f w

theorem sparse_iff : SparseRows t c p ↔ SparseHit t c p := by
  simp only [SparseRows,SparseHit,hit_iff]

def RationalRows (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → SparseRows t c p

theorem RationalRows.hit (h : RationalRows K L) : RationalHit K L :=
  fun I E _ _ A _ _ t c p hr hp hb => sparse_iff.mp (h I E A t c p hr hp hb)

theorem RationalRows.sparse (h : RationalRows K L) : RationalSparse K L := h.hit.sparse

theorem RationalRows.detection (h : RationalRows K L) : RationalDetection K L :=
  h.hit.detection

#print axioms annihilator
#print axioms hit_iff
#print axioms RationalRows.sparse
#print axioms RationalRows.detection
end
end SmithMixed.Flag.Joint.Highest
