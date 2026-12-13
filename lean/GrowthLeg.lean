import GrowthCyclic
import GrowthSplit

/-! Exact and aligned columns on one projected leg of the multiplication
identity. A single high projection serves both families. -/
namespace GrowthLeg
open Matrix Finset GrowthLow GrowthFrame GrowthCyclic GrowthTranspose GrowthCaps GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

structure Leg (g : τ → ℝ) (n D : ℝ) (A a : Matrix (ι × ι) τ ℂ)
    (z : τ → ι × ι → ℂ) (P : Mat ι) : Prop where
  hp : Pᴴ = P
  hi : P * P = P
  exactClip : Clip g (8*n) (2728*D) A (P*A)
  approxClip : Clip g (8*n) (2728*D) a (P*a)
  diff : ‖weighted g (a-A)‖^2 ≤ 2728*D
  cols : (fun t i => a i t) = z
  unit : ∀ t, mass (z t) ≤ 1
  cap : (((8*n : ℝ) : ℂ) • (1 : Mat ι) - (1-P) * covariance g z * (1-P)).PosSemidef
  cost : ∑ t, g t * mass (P *ᵥ z t) ≤ 2728*D

omit [Fintype τ] in
theorem flat_subunit (A : τ → Matrix ι ι ℂ) (hA : ∀ t, ‖A t‖ ≤ 1) :
    Subunit (flat A) := by
  intro t
  have h := pow_le_pow_left₀ (norm_nonneg _) (hA t) 2
  rw [GrowthAlignment.rowSquare,one_pow] at h
  rw [Fintype.sum_prod_type]
  exact h

omit [DecidableEq ι] [Fintype τ] in
theorem columns (u v : Rows ι τ) (U V : Matrix ι ι ℂ) (hv : Vᴴ = V) :
    (fun t i => (physical U V * flat (arm u v)) i t) = vectors U V u v := by
  funext t
  change physical U V *ᵥ (fun i : ι × ι => arm u v t i.1 i.2) = _
  simp only [arm_entry]
  exact GrowthHigh.pair_congr U V hv _ _

omit [DecidableEq ι] in
theorem column_energy (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (a : Matrix (ι × ι) τ ℂ) (P : Mat ι) :
    ‖weighted g (P*a)‖^2 = ∑ t, g t * mass (P *ᵥ (fun i => a i t)) := by
  rw [GrowthAlignment.rowSquare,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold mass
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [weighted, Matrix.of_apply, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hg _)]
  rfl

theorem clip_cap (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (u v : Rows ι τ)
    (U V : Matrix ι ι ℂ) (hu : Uᴴ = U) (hv : Vᴴ = V) (P : Mat ι) (hp : Pᴴ = P)
    {c d : ℝ} (h : Clip g c d (physical U V * flat (arm u v))
      (P * (physical U V * flat (arm u v)))) :
    ((c : ℂ) • (1 : Mat ι) - (1-P) * covariance g (vectors U V u v) * (1-P)).PosSemidef := by
  let a := physical U V * flat (arm u v)
  have he : a - P*a = (1-P)*a := by rw [Matrix.sub_mul,Matrix.one_mul]
  have hw : weighted g a = physical U V * X g (arm u v) := weighted_mul _ _ _
  have hx : weighted g a * (weighted g a)ᴴ = covariance g (vectors U V u v) := by
    have hh : (physical U V)ᴴ = physical U V := by
      unfold physical
      rw [conjTranspose_kronecker,conjTranspose_transpose_eq_transpose_conjTranspose,hu,hv]
    rw [hw,conjTranspose_mul,hh,← Matrix.mul_assoc,Matrix.mul_assoc (physical U V)]
    exact projected_cov U V hu hv g hg u v
  have hc : Cap c (weighted g (a-P*a)) := h.cap
  unfold Cap at hc
  rw [he,weighted_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp,
    ← Matrix.mul_assoc,Matrix.mul_assoc (1-P) (weighted g a),hx] at hc
  exact hc

/-- For any fixed pair of physical projections, prepare one common high
projection for the exact and aligned legs, with all weighted estimates. -/
theorem prepare (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1)
    (hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)
    (u v : Rows ι τ) (hu : ∀ t, ‖u t‖ = 1) (hv : ∀ t, ‖v t‖ = 1)
    (he : ‖X g A - X g (arm u v)‖^2 ≤
      338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
    (U V : Matrix ι ι ℂ) (hU : Projector U ((Fintype.card ι : ℝ)/256))
    (hV : Projector V ((Fintype.card ι : ℝ)/256)) :
    ∃ P, Leg g (Fintype.card ι) ((∑ t, g t) - (Fintype.card ι : ℝ)^3)
      (physical U V * flat A) (physical U V * flat (arm u v)) (vectors U V u v) P := by
  have hx := flat_subunit A (fun t => (ha t).le)
  have hy := flat_subunit (arm u v) (fun t => by
    simpa only [arm,frobenius_norm_conjTranspose,hu,hv,one_mul] using
      frobenius_norm_mul (u t)ᴴ (v t))
  obtain ⟨ht,ht'⟩ := physical_proj U V hU.1 hU.2.1 hV.1 hV.2.1
  obtain ⟨P,hp,hi,ex,ap,hd⟩ := exists_clip g (flat A) (flat (arm u v)) (Y g B C)
    (Fintype.card ι) ((∑ t, g t) - (Fintype.card ι : ℝ)^3) (Nat.cast_nonneg _) hx hy
    (by rw [RCLike.ofReal_natCast]; exact frame A B C g hg hid)
    (defectFrame A B C g hg ha hb hc hid) he (physical U V) ht ht'
  have hz := columns u v U V hV.1
  refine ⟨P,hp,hi,ex,ap,?_,hz,?_,clip_cap g hg u v U V hU.1 hV.1 P hp ap,?_⟩
  · rw [weighted_sub,norm_sub_rev,← weighted_sub]
    exact hd
  · rw [← hz]
    exact ap.orig
  · rw [← hz,← column_energy g hg]
    exact ap.mass

#print axioms columns
#print axioms column_energy
#print axioms clip_cap
#print axioms prepare
end
end GrowthLeg
