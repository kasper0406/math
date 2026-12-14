import GrowthOrbitSelect

/-! Scale required to complete the selected wire vectors to tight frames. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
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


def stretch (q u : ℝ) := 1 + (6/u^2)*Real.sqrt (1/q)
def factor (q l u : ℝ) :=
  stretch q u ^3 + 2*((u + Real.sqrt (1/q)*l) + 3*(6/u^2)*Real.sqrt (1/q))

omit [Fintype J] [Field K] [DecidableEq K] [Fintype K] in
theorem join {d L₀ : ℝ} {a b c : ℂ} (ha : ‖a-2*b‖ ≤ d) (hb : ‖c-b‖ ≤ L₀) :
    ‖a-2*c‖ ≤ d+2*L₀ := by
  rw [show a-2*c = (a-2*b)-2*(c-b) by ring]
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

include hχ h hxy hyz hzx in
theorem from_sample (u : ℝ) (hu : 0 < u) (hu' : 2*(1/n) ≤ u^2)
    (A B C : L) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (hs : ∀ S : Finset D, (S.card:ℝ) ≤ 6/u^2 →
      ‖(stretch n u:ℂ)^3 * (A*(B*C)).trace - 2*sample χ X Y Z A B C S‖ ≤ stretch n u ^3) :
    ‖eval P (stretch n u ^3) (term A B C)‖ ≤ factor n m u := by
  obtain ⟨S,hn,he⟩ := select χ hχ h X Y Z hxy hyz hzx A B C ha hb hc u hu hu'
  rw [eval,term_trace,Complex.ofReal_pow]
  exact join (hs S hn) he

def index (X : J → K) (t : D) : K × K := (t.2.1,X t.1 + t.2.2)

omit [Fintype K] [DecidableEq K] [Fintype J] in
include hxy in
theorem unique (S : Finset D) :
    Function.Injective (fun t : S => (index X t,index Y t,index Z t)) := by
  intro t s he
  simp only [index,Prod.mk.injEq] at he
  have hh : t.val.1=s.val.1 := hxy (by linear_combination he.1.2 - he.2.1.2)
  have he' := he.1.2
  rw [hh] at he'
  exact Subtype.ext (Prod.ext hh (Prod.ext he.1.1 (add_left_cancel he')))

#print axioms from_sample
#print axioms unique
end
end GrowthOrbit
