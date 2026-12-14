import GrowthMubSignFlip
import Mathlib.Analysis.Matrix.Order

/-! A sign flip for arbitrary products tested against three bounded frames,
obtained by completing each to a tight frame of the same bound. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K L T : Type} [Fintype K] [Fintype L] [Fintype T]
local notation "M" => Matrix K K ℂ
local notation "V" => Matrix L L ℂ
local notation "I" => L × L × L

open scoped ComplexOrder MatrixOrder
variable [DecidableEq K]

theorem sign_complete (x : L → K → ℂ) (r : ℝ)
    (hx : ((r:ℂ) • (1:M) - ∑ i, proj (x i)).PosSemidef) :
    ∃ x' : L ⊕ K → K → ℂ, (∀ i, x' (.inl i) = x i) ∧
      ∑ i, proj (x' i) = (r:ℂ) • (1:M) := by
  obtain ⟨W, hw⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.nonneg
  let w (i j : K) := W j i
  refine ⟨Sum.elim x w, fun _ => rfl, ?_⟩
  rw [Fintype.sum_sum_type]
  change ∑ i, proj (x i) + ∑ i, proj (w i) = _
  rw [← col_sum w,show columns w = W by rfl]
  exact (sub_eq_iff_eq_add'.mp hw).symm

variable (x y z : L → K → ℂ) (r : ℝ) (hr : 0 ≤ r)
include hr in
theorem sign_tight
    (hx : ∑ i, proj (x i) = (r:ℂ) • (1:M))
    (hy : ∑ i, proj (y i) = (r:ℂ) • (1:M))
    (hz : ∑ i, proj (z i) = (r:ℂ) • (1:M))
    (f : T → I) (hf : Function.Injective f) (A B C : M) :
    ‖(r:ℂ)^3 * (A * (B * C)).trace - 2*∑ t,
      ((leg (x (f t).1) (y (f t).2.1))ᴴ * A).trace *
      (((leg (y (f t).2.1) (z (f t).2.2))ᴴ * B).trace *
       ((leg (z (f t).2.2) (x (f t).1))ᴴ * C).trace)‖ ≤ r^3 * growth A B C := by
  classical
  have he := flip_indices f hf (encode x y A) (encode y z B) (encode z x C)
  rw [encode_mul y z x r hz,Matrix.mul_smul,encode_mul x y x r hy,
    trace_smul,trace_smul,encode_trace x r hx,smul_eq_mul,smul_eq_mul,
    show (r:ℂ)*((r:ℂ)*((r:ℂ)*(A*(B*C)).trace)) = (r:ℂ)^3*(A*(B*C)).trace by ring,
    growth,encode_norm x y r hx hy hr,encode_norm y z r hy hz hr,encode_norm z x r hz hx hr] at he
  have hd (P Q R : V) (p : I) :
      term P Q R p p = P p.1 p.2.1 * (Q p.2.1 p.2.2 * R p.2.2 p.1) := rfl
  simp only [hd,encode_entry] at he
  refine he.trans_eq ?_
  unfold growth
  ring

include hr in
theorem sign_flip
    (hx : ((r:ℂ) • (1:M) - ∑ i, proj (x i)).PosSemidef)
    (hy : ((r:ℂ) • (1:M) - ∑ i, proj (y i)).PosSemidef)
    (hz : ((r:ℂ) • (1:M) - ∑ i, proj (z i)).PosSemidef)
    (f : T → I) (hf : Function.Injective f) (A B C : M) :
    ‖(r:ℂ)^3 * (A * (B * C)).trace - 2*∑ t,
      ((leg (x (f t).1) (y (f t).2.1))ᴴ * A).trace *
      (((leg (y (f t).2.1) (z (f t).2.2))ᴴ * B).trace *
       ((leg (z (f t).2.2) (x (f t).1))ᴴ * C).trace)‖ ≤ r^3 * growth A B C := by
  obtain ⟨u,ux,hu⟩ := sign_complete x r hx
  obtain ⟨v,vy,hv⟩ := sign_complete y r hy
  obtain ⟨w,wz,hw⟩ := sign_complete z r hz
  let g (t : T) : (L ⊕ K) × (L ⊕ K) × (L ⊕ K) :=
    (.inl (f t).1,.inl (f t).2.1,.inl (f t).2.2)
  have hg : Function.Injective g := by
    intro t s h
    simp only [g,Prod.mk.injEq,Sum.inl.injEq] at h
    exact hf (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  simpa only [g,ux,vy,wz] using sign_tight u v w r hr hu hv hw g hg A B C

#print axioms sign_flip
end
end GrowthMub
