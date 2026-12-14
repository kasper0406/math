import GrowthFusionBand
import GrowthTripleModel

/-! Round log stretches down to integer frequencies. The unweighted
and tilted phase bounds charge different norms of the same term. -/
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


def freq (r : ℤ) (p : D) : ℤ := r + (⌊a p.1⌋ + ⌊b p.2.1⌋ + ⌊c p.2.2⌋)

omit [DecidableEq ι] in
theorem basic (f : D → ℂ) (G : ℝ) (hf : PhaseBound f G) (r : ℤ) :
    Harm f (freq a b c r) G := by
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
  have he (p : D) : f p * z^(freq a b c r p) =
      z^r * (f p * (z^⌊a p.1⌋ * z^⌊b p.2.1⌋ * z^⌊c p.2.2⌋)) := by
    simp only [freq,zpow_add₀ hn]
    ring
  simp_rw [he]
  rw [← mul_sum,norm_mul,norm_zpow,hz,_root_.one_zpow,one_mul]
  exact hf (fun i => z^⌊a i⌋) (fun i => z^⌊b i⌋) (fun i => z^⌊c i⌋)
    (fun _ => by simp [norm_zpow,hz]) (fun _ => by simp [norm_zpow,hz])
    (fun _ => by simp [norm_zpow,hz])

def Spectra (P X : U) (a : I → ℝ) : Prop :=
  ∀ x : I → ℂ, ‖P * column x‖ =
    √(∑ i, ‖(exp (a i) : ℂ) * (X *ᵥ x) i‖^2)

def stretch (v : I → ℂ) (z : ℂ) (i : I) :=
  (exp (⌊a i⌋:ℝ):ℂ) * (X *ᵥ v) i * z^⌊a i⌋

omit [DecidableEq ι] in
theorem length (hx : Spectra L X a) (v : I → ℂ) (z : ℂ) (hz : ‖z‖=1) :
    √(∑ i, ‖stretch X a v z i‖^2) ≤ ‖L * column v‖ := by
  rw [hx]
  refine sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  simp only [stretch,norm_mul,norm_zpow,hz,_root_.one_zpow,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (Int.floor_le _)) (norm_nonneg _)) _

omit [Fintype τ] in
include hX hY hZ in
theorem tilted (hx : Spectra L X a) (hy : Spectra M Y b) (hz : Spectra N Z c)
    (t : τ) (r : ℤ) :
    Harm (tilt (GrowthTriple.atom A B C X Y Z t) (freq a b c r)) (freq a b c r)
      (exp r * (cost A B C L M N t / n)) := by
  intro w hw
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; simp)
  let u := stretch X a (flat A t) w
  let v := stretch Y b (flat B t) w
  let s := stretch Z c (flat C t) w
  have he (p : D) : tilt (GrowthTriple.atom A B C X Y Z t) (freq a b c r) p *
      w ^ freq a b c r p =
      ((exp r:ℂ)*w^r) * (star (target X Y Z p) * (u p.1*v p.2.1*s p.2.2) / (n:ℂ)) := by
    simp only [tilt,GrowthTriple.atom,freq,u,v,s,stretch,zpow_add₀ hn,Int.cast_add,exp_add,
      Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [← mul_sum,← sum_div,norm_mul,norm_mul,norm_div,norm_zpow,hw,_root_.one_zpow,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (exp_pos _).le
  apply (dual X Y Z hX hY hZ u v s).trans
  exact mul_le_mul (mul_le_mul (length L X a hx _ w hw) (length M Y b hy _ w hw)
    (by positivity) (norm_nonneg _)) (length N Z c hz _ w hw) (by positivity) (by positivity)

#print axioms basic
#print axioms tilted
end
end GrowthFusion.Filter
