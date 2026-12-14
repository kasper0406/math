import GrowthTripleErrorAdapt

/-! The residual of a possibly inexact formula transforms unitarily.
Its full phase response is charged at the relative Frobenius error. -/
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

open scoped Kronecker

theorem Orth.prod {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (hp : Orth P) (hq : Orth Q) : Orth (P ⊗ₖ Q) := by
  unfold Orth
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    hp.1,hp.2,hq.1,hq.2,one_kronecker_one]
  exact ⟨rfl,rfl⟩

def residual (p : D) : ℂ :=
  raw p - ∑ t, flat A t p.1 * (flat B t p.2.1 * flat C t p.2.2)

def discrepancy (p : D) : ℂ :=
  target X Y Z p -
    ∑ t, (X *ᵥ flat A t) p.1 * (Y *ᵥ flat B t) p.2.1 * (Z *ᵥ flat C t) p.2.2

theorem discrepancy_eq : discrepancy A B C X Y Z =
    (X ⊗ₖ (Y ⊗ₖ Z)) *ᵥ residual A B C := by
  funext p
  unfold discrepancy
  simp_rw [distribute]
  rw [sum_comm]
  simp only [← mul_sum,← action,mulVec,dotProduct,residual,kroneckerMap_apply,
    mul_sub,sum_sub_distrib,linear]

theorem invariant (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) :
    ∑ p, ‖discrepancy A B C X Y Z p‖^2 = ∑ p, ‖residual A B C p‖^2 := by
  rw [discrepancy_eq,(hX.prod (hY.prod hZ)).energy]

def extra (p : D) : ℂ := star (target X Y Z p) * discrepancy A B C X Y Z p / (n:ℂ)

omit [DecidableEq ι] in
theorem identity (p : D) :
    extra A B C X Y Z p + ∑ t, atom A B C X Y Z t p = (mass X Y Z p : ℂ) := by
  unfold extra discrepancy atom mass
  rw [← sum_div,← mul_sum,← add_div,← mul_add,sub_add_cancel,mul_comm (star _),
    Complex.star_def,Complex.mul_conj,Complex.ofReal_div,Complex.sq_norm]

theorem total (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) :
    (∑ p, ‖target X Y Z p‖^2) = n^3 := by
  rw [Fintype.sum_prod_type]
  have he (i : I) : ∑ p : (ι × ι) × (ι × ι), ‖target X Y Z (i,p)‖^2 = n := by
    rw [Fintype.sum_prod_type]
    exact balanced_left X Y Z hX hY hZ i
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

theorem extra_le (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    ∑ p, ‖extra A B C X Y Z p‖ ≤ n^2 * ε := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖target X Y Z p‖)
    (fun p => ‖discrepancy A B C X Y Z p‖)
  rw [total _ _ _ hX hY hZ,invariant _ _ _ _ _ _ hX hY hZ] at hh
  simp only [extra,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hn.le,
    ← sum_div]
  rw [div_le_iff₀ hn]
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

theorem extra_phase (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    PhaseBound (extra A B C X Y Z) (n^2 * ε) := by
  intro x y z hx hy hz
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,hx,hy,hz,mul_one] using extra_le A B C X Y Z hX hY hZ hn hε he

#print axioms invariant
#print axioms extra_phase
end
end GrowthTriple
