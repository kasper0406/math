import GrowthGadgetMM
import GrowthTurn

/-! A capped resolution for every coordinate slice, with row and
column energies recorded in the coordinates of the first factor. -/
namespace GrowthLocal
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def entry (A : M) (x : ι × ι) := ‖unitFactor A x.1 x.2‖

def across (B C : M) (x : ι × ι) :=
  ‖Matrix.of fun _ : Unit => fun k => star (unitFactor B x.2 k)‖ *
  ‖Matrix.of fun _ : Unit => fun k => unitFactor C k x.1‖

theorem energy (A : M) : ∑ x, entry A x ^ 2 ≤ 1 := by
  simp only [entry,Fintype.sum_prod_type,← GrowthAlignment.rowSquare]
  by_cases ha : A = 0
  · simp [ha,unitFactor]
  rw [unit_norm A ha,one_pow]

theorem joint (B C : M) : ∑ x, across B C x ^ 2 ≤ 1 := by
  apply le_trans _ ((mul_le_mul (energy B) (energy C) (by positivity) zero_le_one).trans (one_mul _).le)
  simp only [across,Fintype.sum_prod_type,mul_pow,GrowthAlignment.rowSquare,
    Fintype.sum_unique,Matrix.of_apply,norm_star,entry]
  rw [sum_comm (f:=fun i j => (∑ k, ‖unitFactor B j k‖ ^ 2) *
    ∑ k, ‖unitFactor C k i‖ ^ 2)]
  simp only [← mul_sum,← sum_mul]
  rw [sum_comm (f:=fun i k => ‖unitFactor C k i‖ ^ 2)]


variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "γ" => (∑ t, weights A B C t)

def share (t : τ) (x : ι × ι) :=
  min 1 (weights A B C t * entry (A t) x * across (B t) (C t) x)

omit [Fintype τ] in
theorem share_pos (t : τ) (x : ι × ι) : 0 ≤ share A B C t x := by
  unfold share entry across weights growth
  positivity

include hid in
theorem local_bound (x : ι × ι) : n ≤ ∑ t, share A B C t x := by
  obtain ⟨i,j⟩ := x
  let y := fun t => Matrix.of fun _ : Unit => fun k => star (unitFactor (B t) j k)
  let z := fun t => Matrix.of fun _ : Unit => fun k => unitFactor (C t) k i
  let a := fun t => (weights A B C t : 𝕜) * unitFactor (A t) i j
  have he : ∑ t, a t • ((y t)ᴴ * z t) = 1 := by
    ext k l
    have hu := congrArg (fun D => D (i,j,l) (i,j,k)) hid
    simp only [Matrix.sum_apply, term_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and] at hu
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_unique, y,z, conjTranspose_apply,Matrix.of_apply,star_star, Matrix.one_apply]
    simp only [eq_comm (a:=k) (b:=l),← hu]
    refine sum_congr rfl fun t _ => ?_
    conv_rhs => rw [← GrowthTurn.restore (A t),← GrowthTurn.restore (B t),
      ← GrowthTurn.restore (C t)]
    simp only [a,weights,growth,RCLike.ofReal_mul]
    ring
  have h := GrowthGadget.clipped a y z he
  simpa only [a,y,z,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (weights_nonneg A B C _),
    share,entry,across] using h

include hid in
theorem total : n^3 ≤ ∑ t, ∑ x, share A B C t x := by
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) (fun x _ => local_bound A B C hid x)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at h
  exact le_trans (by ring_nf; exact le_rfl) h

#print axioms total
end
end GrowthLocal
