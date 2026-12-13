import GrowthCaps
import GrowthOverlap
import GrowthProjection

/-! Trace retained by row projections and a weight threshold.
The argument uses the dual-frame estimate separately at each physical site. -/
namespace GrowthRetain
open Matrix Finset GrowthFrame GrowthExact GrowthCaps
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {τ : Type*} [Fintype τ]

/-- Restricting to small values of r preserves at least three quarters
of the target mass. Zero excess is included. -/
theorem threshold (g r : τ → ℝ) (n D : ℝ) (hg : ∀ t,0 ≤ g t) (hr : ∀ t,0 ≤ r t)
    (hn : 0 < n) (hG : n^3 ≤ ∑ t,g t) (hm : ∑ t,g t*r t ≤ 8184*D) :
    3*n^3/4 ≤ ∑ t ∈ univ.filter (fun t => r t ≤ 32768*D/n^3),g t := by
  let s := 32768*D/n^3
  have hp (t : τ) : 0 ≤ g t*r t := mul_nonneg (hg t) (hr t)
  have hd : 0 ≤ D := by linarith only [hm, sum_nonneg (s := univ) (fun t _ => hp t)]
  rw [sum_filter]
  rcases hd.eq_or_lt with he | he
  · have eq (t : τ) : (if r t ≤ 32768*D/n^3 then g t else 0) = g t := by
      split
      · rfl
      · next h =>
        have h1 := (single_le_sum (s := univ) (fun i _ => hp i) (mem_univ t)).trans hm
        have h2 : r t ≠ 0 := (lt_of_le_of_lt (by positivity) (lt_of_not_ge h)).ne'
        exact ((mul_eq_zero.mp (le_antisymm (by linarith only [h1,he]) (hp t))).resolve_right h2).symm
    simp only [eq]
    linarith only [hG,pow_pos hn 3]
  have hs : 0 < s := by unfold s; positivity
  have heq : s * (n^3/4) = 8192*D := by
    unfold s
    rw [← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn.ne')]
    ring
  have hb : s * ((∑ t,g t) - ∑ t, if r t ≤ s then g t else 0) ≤ ∑ t,g t*r t := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun t _ => ?_
    split
    · simpa only [sub_self,mul_zero] using hp t
    · next ht =>
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (hg t)
  have hl := le_of_mul_le_mul_left (hb.trans (hm.trans
    (show 8184*D ≤ s * (n^3/4) by rw [heq]; linarith only [he]))) hs
  unfold s at hl
  linarith only [hG,hl]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem row_loss (u : Matrix Unit ι ℂ) (U : Matrix ι ι ℂ) (hu : ‖u‖=1)
    (ha : Uᴴ=U) (hi : U*U=U) :
    ‖u*(1-U)‖^2 = 1 - ‖u*U‖^2 := by
  have he : u*(u*U)ᴴ = (u*U)*(u*U)ᴴ := by
    rw [conjTranspose_mul,ha,Matrix.mul_assoc,← Matrix.mul_assoc U U,hi]
  rw [Matrix.mul_sub,Matrix.mul_one,rect_diff,he,rect_trace,RCLike.ofReal_re,hu]
  ring

theorem row_bound (u : Matrix Unit ι ℂ) (U : Matrix ι ι ℂ) (hu : ‖u‖=1)
    (ha : Uᴴ=U) (hi : U*U=U) : ‖u*U‖ ≤ 1 := by
  have he := row_loss u U hu ha hi
  nlinarith only [he,sq_nonneg ‖u*(1-U)‖,norm_nonneg (u*U)]

theorem outer_norm (u v : Matrix Unit ι ℂ) (hv : ‖v‖=1) :
    ‖uᴴ*v‖ = ‖u‖ := by
  apply le_antisymm
  · simpa only [frobenius_norm_conjTranspose,hv,mul_one] using frobenius_norm_mul uᴴ v
  · simpa only [Matrix.mul_assoc, GrowthAligned.unitSquare v hv, Matrix.mul_one,
      frobenius_norm_conjTranspose,hv,mul_one] using frobenius_norm_mul (uᴴ*v) vᴴ

omit [Fintype τ] in
theorem project_columns (g : τ → ℝ) (A : τ → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) :
    (P ⊗ₖ (1 : Matrix ι ι ℂ)) * X g A = X g (fun t => P * A t) := by
  ext ⟨i,j⟩ t
  simp [X,Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,ite_mul,mul_ite,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem frame_sq (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (A : τ → Matrix ι ι ℂ) :
    ‖X g A‖^2 = ∑ t,g t * ‖A t‖^2 := by
  have h := normDiff A (fun _ => 0) g hg
  have hz : X g (fun _ => (0 : Matrix ι ι ℂ)) = 0 := by ext; simp [X]
  simpa only [hz,sub_zero] using h

variable (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ)
  (hg : ∀ t,0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
  (hc : ∀ t, ‖C t‖ = 1)
  (hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)

include hg ha hb hc hid

/-- Loss on a single physical site. The other factor of each outer
product is a unit row, so the projected energy is exactly the loss. -/
theorem site_loss (u v : τ → Matrix Unit ι ℂ)
    (hu : ∀ t, ‖u t‖ = 1) (hv : ∀ t, ‖v t‖ = 1)
    (he : ‖X g A - X0 g (fun t => (u t)ᴴ * v t)‖^2 ≤
      338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
    (U : Matrix ι ι ℂ) (hU : Projector U ((Fintype.card ι : ℝ)/256)) :
    ∑ t, g t * (1-‖u t * U‖^2) ≤ (Fintype.card ι : ℝ)^3 / 64 +
      680 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  obtain ⟨hU,hi,ht⟩ := hU
  let P := (1-U) ⊗ₖ (1 : Matrix ι ι ℂ)
  have hh : (1-U)ᴴ = 1-U := by rw [conjTranspose_sub,conjTranspose_one,hU]
  have hp : Pᴴ=P := by unfold P; rw [conjTranspose_kronecker,hh,conjTranspose_one]
  have hj : P*P=P := by
    unfold P
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul,hi,sub_self,sub_zero]
  have h := proj_approx A B C g hg ha hb hc hid P hp hj _ he
  unfold P X0 at h
  rw [project_columns,frame_sq g hg,trace_kronecker,trace_one,mul_comm (1-U).trace,
    ← RCLike.ofReal_natCast (K := ℂ), RCLike.re_ofReal_mul] at h
  have heq (t : τ) : ‖(1-U)*((u t)ᴴ*v t)‖^2 = 1-‖u t*U‖^2 := by
    rw [← row_loss (u t) U (hu t) hU hi, ← outer_norm (u t*(1-U)) (v t) (hv t),
      conjTranspose_mul,hh,Matrix.mul_assoc]
  simp only [heq] at h
  refine h.trans (add_le_add_left ?_ _)
  change RCLike.re (1-U).trace ≤ _ at ht
  have hh' := mul_le_mul_of_nonneg_left ht (sq_nonneg (Fintype.card ι : ℝ))
  linarith only [hh']

/-- For any subset retaining at least three quarters of n³ in weight,
the three compressed rows retain trace at least n³/2. -/
theorem rank_bound (u v w : τ → Matrix Unit ι ℂ)
    (hu : ∀ t, ‖u t‖ = 1) (hv : ∀ t, ‖v t‖ = 1) (hw : ∀ t, ‖w t‖ = 1)
    (heA : ‖X g A - X0 g (fun t => (u t)ᴴ * v t)‖^2 ≤
      338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
    (heB : ‖X g B - X0 g (fun t => (v t)ᴴ * w t)‖^2 ≤
      338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
    (heC : ‖X g C - X0 g (fun t => (w t)ᴴ * u t)‖^2 ≤
      338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
    (U V W : Matrix ι ι ℂ)
    (hU : Projector U ((Fintype.card ι : ℝ)/256))
    (hV : Projector V ((Fintype.card ι : ℝ)/256))
    (hW : Projector W ((Fintype.card ι : ℝ)/256))
    (J : Finset τ) (hJ : 3*(Fintype.card ι : ℝ)^3/4 ≤ ∑ t ∈ J,g t)
    (R : ℝ) (hR : (Fintype.card τ : ℝ) ≤ R)
    (hd : (∑ t, g t) - (Fintype.card ι : ℝ)^3 ≤ (Fintype.card ι : ℝ)^3/65536) :
    (Fintype.card ι : ℝ)^3 ≤ 2 * Real.sqrt R *
      ‖GrowthOverlap.partialSum g (fun t => u t*U) (fun t => v t*V) (fun t => w t*W) J‖ := by
  have hid' := cycleId A B C g hid
  have hid'' := cycleId B C A g hid'
  have h1 := site_loss A B C g hg ha hb hc hid u v hu hv heA U hU
  have h2 := site_loss B C A g hg hb hc ha hid' v w hv hw heB V hV
  have h3 := site_loss C A B g hg hc ha hb hid'' w u hw hu heC W hW
  have h := GrowthOverlap.trace_loss g (fun t => u t*U) (fun t => v t*V)
    (fun t => w t*W) J univ hg (subset_univ J)
    (fun t => row_bound _ _ (hu t) hU.1 hU.2.1)
    (fun t => row_bound _ _ (hv t) hV.1 hV.2.1)
    (fun t => row_bound _ _ (hw t) hW.1 hW.2.1)
  simp only [mul_add,sum_add_distrib] at h
  have htr := (GrowthOverlap.trace_bound g (fun t => u t*U) (fun t => v t*V)
    (fun t => w t*W) J hg).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      ((Nat.cast_le.mpr (card_le_univ J)).trans hR)) (norm_nonneg _))
  linarith only [h1,h2,h3,h,hJ,htr,hd,pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) 3]

#print axioms threshold
#print axioms site_loss
#print axioms rank_bound
end
end GrowthRetain
