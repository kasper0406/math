import GrowthOrbitScale
import GrowthMubSignPSD

/-! Complete the selected wire vectors to scaled Parseval frames and
change signs at the selected triples. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
open scoped ComplexOrder
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
local notation "n" => (Fintype.card K:ℝ)
local notation "m" => (Fintype.card J:ℝ)
local notation "R" => (m*n^2)
local notation "D" => J × K × K
local notation "L" => Matrix K K ℂ
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
variable (χ : AddChar K ℂ) (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (X Y Z : J → K)
local notation "f" => family (chirp χ)
variable (hxy : Function.Injective (fun j => X j - Y j))
    (hyz : Function.Injective (fun j => Y j - Z j))
    (hzx : Function.Injective (fun j => Z j - X j))
local notation "P" => probe (dict χ X Y) (dict χ Y Z) (dict χ Z X)


def sectionVec (S : Finset D) (i : K × K) : K → ℂ :=
  if i ∈ S.image (index X) then chirp χ i else 0

include hχ h in
omit [Fintype J] in
theorem PSD (S : Finset D) (u : ℝ) (hs : (S.card:ℝ) ≤ 6/u^2) :
    ((stretch n u : ℂ) • (1:L) - ∑ i, proj (sectionVec χ X S i)).PosSemidef := by
  refine sign_psd (GrowthMub.frame χ hχ h) (S.image (index X)) (Real.sqrt (1/n)) _
    (by positivity) (Real.sq_sqrt (by positivity)).symm.le ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_trans (Nat.cast_le.mpr card_image_le) hs) (by positivity))

omit [Fintype J] in
theorem included (S : Finset D) (t : S) :
    sectionVec χ X S (index X t) = family (chirp χ) X t := by
  rw [sectionVec,ite_eq_left (mem_image_of_mem _ t.property)]
  rfl

include hχ h hxy in
omit [Fintype J] in
theorem signs (A B C : L) (S : Finset D) (u : ℝ) (hs : (S.card:ℝ) ≤ 6/u^2) :
    ‖(stretch n u:ℂ)^3 * (A*(B*C)).trace - 2*sample χ X Y Z A B C S‖ ≤
      stretch n u ^3 * growth A B C := by
  let g (t : S) := (index X t,index Y t,index Z t)
  have he := sign_flip _ _ _ (stretch n u) (by unfold stretch; positivity)
    (PSD χ hχ h X S u hs) (PSD χ hχ h Y S u hs) (PSD χ hχ h Z S u hs)
    g (unique X Y Z hxy S) A B C
  simp only [g,included] at he
  rw [sample,Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact he

include hχ h hxy hyz hzx in
theorem dual (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2) (A B C : L)
    (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1) :
    ‖eval P (stretch n u ^3) (term A B C)‖ ≤ factor n m u := by
  apply from_sample χ hχ h X Y Z hxy hyz hzx u hu hu' A B C ha hb hc
  intro S hs
  simpa only [growth,ha,hb,hc,mul_one] using signs χ hχ h X Y Z hxy A B C S u hs

#print axioms PSD
#print axioms signs
#print axioms dual
end
end GrowthOrbit
