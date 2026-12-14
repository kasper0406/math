import GrowthGridExact

/-! A single fully merged group satisfies every polynomial and
power test with one unit product per target. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}

def leftUnit (A : Finset K) (t : ↥A) (i : K) : K := if t.val = i then 1 else 0
def rightUnit (A : Finset K) (j : Fin A.card) (t : ↥A) (i : K) (l : Fin A.card) : K :=
  if j = l then leftUnit A t i else 0
def outUnit (A : Finset K) (t : ↥A) (_ : Unit) := leftUnit A t

theorem dense (hs : A ⊆ S) (hn : S.card+1 = 2*A.card)
    {v : Fin A.card → K} {j : Fin A.card} (hv : v j = 1) :
    realizes A (leftUnit A) (rightUnit A j) (outUnit A) S (fun _ _ _ => 1) v := by
  intro i hi g r hr P hp
  rw [together (hs hi) P r (by omega),sum_eq_single (⟨i,hi⟩ : ↥A)]
  · rw [sum_eq_single j]
    · simp [leftUnit,rightUnit,outUnit,ite_mul,hi,hv]
    · intro l _ hl
      simp [rightUnit,hl.symm]
    simp
  · intro l _ hl
    have hh : l.val ≠ i := fun h => hl (Subtype.ext h)
    simp [outUnit,leftUnit,hh]
  simp

theorem dense_cost (A : Finset K) (j : Fin A.card) :
    price A (leftUnit A) (rightUnit A j) (outUnit A) = A.card := by
  have ha (t : ↥A) : len A (leftUnit A t) = 1 := by
    unfold len
    rw [sum_eq_single t.val]
    · simp [leftUnit]
    · intro i _ hi
      simp [leftUnit,hi.symm]
    exact fun h => (h t.property).elim
  have hb (t : ↥A) : second A (rightUnit A j t) = 1 := by
    unfold second
    rw [sum_eq_single t.val]
    · rw [len,sum_eq_single j]
      · simp [rightUnit,leftUnit]
      · intro l _ hl
        simp [rightUnit,hl.symm]
      simp
    · intro i _ hi
      simp [len,rightUnit,leftUnit,hi.symm]
    exact fun h => (h t.property).elim
  have hc (t : ↥A) : third A (outUnit A t) = 1 := by
    simp [third,outUnit,ha]
  simp only [price,ha,hb,hc,mul_one]
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]

#print axioms dense
#print axioms dense_cost
end
end GrowthGrid
