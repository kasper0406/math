import GrowthFusionLaw

/-! A group of products may pay a common phase bound after summation.
Keep individual attenuations on the residual ramps. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section

open Matrix GrowthTriple GrowthFilter GrowthExact
open scoped Matrix.Norms.Frobenius
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N X Y Z : Matrix (ι × ι) (ι × ι) ℂ) (a b c : (ι × ι) → ℝ)
  (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))

variable {σ : Type} [Fintype σ] [DecidableEq σ] (P : τ → σ) (B0 : σ → ℝ)
local notation "fiber" => (fun s => univ.filter (fun t => P t = s))


def Response : Prop :=
  (∀ s, 0 ≤ B0 s) ∧ ∀ X Y Z : U, Orth X → Orth Y → Orth Z →
    ∀ s, PhaseBound (fun p => ∑ t ∈ fiber s, GrowthTriple.atom A B C X Y Z t p) (B0 s/n)

def pair (r : ℤ) (t : τ) :=
  ∑ p, GrowthTriple.atom A B C X Y Z t p * ((freq a b c r p).toNat : ℂ)

def kernelTerm (r : ℤ) (d : ℕ) (t : τ) :=
  ∑ p, GrowthTriple.atom A B C X Y Z t p * ((d-(freq a b c r p-d).natAbs:ℕ) : ℂ)

omit [Fintype τ] [DecidableEq ι] in
theorem decomposition (r : ℤ) (d : ℕ) (t : τ) :
    pair A B C X Y Z a b c r t =
      kernelTerm A B C X Y Z a b c r d t +
      2 * pair A B C X Y Z a b c (r-d) t -
        pair A B C X Y Z a b c (r-2*d) t := by
  unfold pair kernelTerm
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have he : (freq a b c r p).toNat + (freq a b c (r-2*d) p).toNat =
      (d-(freq a b c r p-d).natAbs) + 2*(freq a b c (r-d) p).toNat := by
    unfold freq
    omega
  rw [eq_sub_iff_add_eq,← mul_add,mul_left_comm (2:ℂ),← mul_add]
  congr 1
  exact_mod_cast he

omit [Fintype τ] in
include hX hY hZ in
theorem tail (hx : Spectra L X a) (hy : Spectra M Y b) (hz : Spectra N Z c)
    (r : ℤ) (t : τ) (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (hr : (r:ℝ) ≤ v+6) :
    ‖pair A B C X Y Z a b c r t‖ ≤
      g t*u/n + 4*exp 7 * (cost A B C L M N t * exp (v-u))/n := by
  have hh := ramp (by unfold cost; positivity)
    (basic a b c _ _ (GrowthTriple.phase A B C X Y Z hX hY hZ t) r)
    (tilted A B C L M N X Y Z a b c hX hY hZ hx hy hz t r) ⌊u⌋₊
  apply hh.trans
  apply add_le_add
  · rw [← mul_div_assoc,mul_comm (⌊u⌋₊:ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le hu) (by unfold growth; positivity)) (by positivity)
  have he : exp (-(⌊u⌋₊:ℝ))*exp r ≤ exp 7 * exp (v-u) := by
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [Nat.lt_floor_add_one u,hr])
  calc
    _ = exp (-(⌊u⌋₊:ℝ))*exp r * (4*cost A B C L M N t/n) := by ring
    _ ≤ exp 7 * exp (v-u) * (4*cost A B C L M N t/n) :=
      mul_le_mul_of_nonneg_right he (by unfold cost; positivity)
    _ = _ := by ring

omit [Fintype τ] in
include hX hY hZ in
theorem paid (hx : Spectra L X a) (hy : Spectra M Y b) (hz : Spectra N Z c)
    (r : ℤ) (t : τ) (u : ℝ) (hu : 0 ≤ u) (w v : ℝ) (hr : (r:ℝ) ≤ v+5) :
    (pair A B C X Y Z a b c r t).re ≤
      (kernelTerm A B C X Y Z a b c r ⌊w⌋₊ t).re +
      (3*g t*u/n + 12*exp 7 * (cost A B C L M N t * exp (v-w-u))/n) := by
  have h1 := tail A B C L M N X Y Z a b c hX hY hZ hx hy hz
    (r-⌊w⌋₊) t u hu (v-w) (by push_cast; linarith only [hr,Nat.lt_floor_add_one w])
  have h2 := tail A B C L M N X Y Z a b c hX hY hZ hx hy hz
    (r-2*⌊w⌋₊) t u hu (v-w) (by push_cast; linarith [Nat.lt_floor_add_one w,Nat.cast_nonneg (α:=ℝ) ⌊w⌋₊])
  rw [decomposition _ _ _ _ _ _ _ _ _ r ⌊w⌋₊,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  have hs : 3*g t*u/n + 12*exp 7 * (cost A B C L M N t * exp (v-w-u))/n =
      3 * (g t*u/n + 4*exp 7 * (cost A B C L M N t * exp (v-w-u))/n) := by ring
  rw [hs]
  linarith only [(Complex.re_le_norm _).trans h1,(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h2)]

omit [Fintype σ] in
include hX hY hZ in
theorem block (h : Response A B C P B0) (r : ℤ) (s : σ) (w : ℝ) (hw : 0 ≤ w) :
    (∑ t ∈ fiber s, (kernelTerm A B C X Y Z a b c r ⌊w⌋₊ t).re) ≤ B0 s*w/n := by
  have ht := ((basic a b c _ _ (h.2 X Y Z hX hY hZ s) r).shift ⌊w⌋₊).tent ⌊w⌋₊
  unfold kernelTerm
  rw [← Complex.re_sum,sum_comm]
  simp only [← sum_mul]
  refine (Complex.re_le_norm _).trans (ht.trans ?_)
  rw [← mul_div_assoc,mul_comm (⌊w⌋₊:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hw) (h.1 s)) (by positivity)

#print axioms decomposition
#print axioms paid
#print axioms block
end
end GrowthFusion.Filter
