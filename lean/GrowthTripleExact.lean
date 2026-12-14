import GrowthTripleDual
import GrowthFront

/-! Transform the coefficient equations by arbitrary local linear maps.
The formulas have full support on every individual leg. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def raw (p : D) : ℂ :=
  if p.2.2.2 = p.1.1 ∧ p.2.2.1 = p.2.1.2 ∧ p.2.1.1 = p.1.2 then 1 else 0

omit [Fintype ι] in
theorem coefficient (hid : ∑ t, term (A t) (B t) (C t) = 1) (p : D) :
    ∑ t, flat A t p.1 * (flat B t p.2.1 * flat C t p.2.2) = raw p := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩,a,b⟩ := p
  have he := congrArg (fun L => L (i,k,a) (b,j,l)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he
  refine he.trans ?_
  simp only [raw]
  split_ifs <;> grind

def linear (p q : D) := X p.1 q.1 * (Y p.2.1 q.2.1 * Z p.2.2 q.2.2)

theorem action (p : D) : ∑ q, linear X Y Z p q * raw q = target X Y Z p := by
  simp only [linear,raw,target,Fintype.sum_prod_type,ite_and,mul_ite,mul_zero,
    mul_one,sum_ite_eq',mem_univ,ite_true,← ite_sum_zero]

omit [DecidableEq ι] [Fintype τ] in
theorem distribute (t : τ) (p : D) :
    (X *ᵥ flat A t) p.1 * (Y *ᵥ flat B t) p.2.1 * (Z *ᵥ flat C t) p.2.2 =
      ∑ q, linear X Y Z p q * (flat A t q.1 * (flat B t q.2.1 * flat C t q.2.2)) := by
  rw [mul_assoc]
  simp only [mulVec,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Fintype.sum_prod_type (fun q : D => linear X Y Z p q *
    (flat A t q.1 * (flat B t q.2.1 * flat C t q.2.2)))]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold linear; ring

theorem rotated (hid : ∑ t, term (A t) (B t) (C t) = 1) (p : D) :
    ∑ t, (X *ᵥ flat A t) p.1 * (Y *ᵥ flat B t) p.2.1 * (Z *ᵥ flat C t) p.2.2 =
      target X Y Z p := by
  simp_rw [distribute]
  rw [sum_comm]
  simp only [← mul_sum,coefficient _ _ _ hid,action]

theorem single (a b : I) (k : ι) :
    target X 1 1 (a,(b.2,k),(k,b.1)) = X a b := by
  simp [target,Matrix.one_apply,ite_and,mul_ite]

theorem full (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    dim (flat A) univ = n^2 := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn)
  obtain ⟨P,_,_,ht,hp⟩ := GrowthFraction.kernel (flat A) univ
  have hz : P=0 := by
    ext a b : 1
    rw [← single P a b k,← rotated A B C P 1 1 hid]
    exact sum_eq_zero fun t _ => by rw [hp t (mem_univ _)]; simp
  rw [hz,trace_zero,map_zero,Fintype.card_prod,Nat.cast_mul,← sq] at ht
  exact (sub_eq_zero.mp ht.symm).symm

theorem full_all (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    dim (flat A) univ = n^2 ∧ dim (flat B) univ = n^2 ∧ dim (flat C) univ = n^2 := by
  have h := GrowthFront.rotate A B C hid
  exact ⟨full A B C hid hn,full B C A h hn,full C A B (GrowthFront.rotate _ _ _ h) hn⟩

#print axioms rotated
#print axioms full_all
end
end GrowthTriple
