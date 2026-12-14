import GrowthSignalOuter
import GrowthSpectral

/-! A robust obstruction to explaining most of a scalar identity by a
low-score table, allowing an arbitrary additive remainder. -/
namespace GrowthSignal
open Matrix GrowthAlignment GrowthFrame GrowthLow GrowthSpectral Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 I U V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
local notation "N" => (Fintype.card I:ℝ)

def Reaches (A : Matrix I I 𝕜) (c e : ℝ) : Prop :=
  ∀ P : Matrix I I 𝕜, Pᴴ=P → P*P=P →
    c * RCLike.re P.trace ≤ RCLike.re (A*P).trace + e

theorem cut (X : Matrix I U 𝕜) (D : Matrix U V 𝕜) (Y : Matrix V I 𝕜) {c e t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (ha : Reaches (X*D*Y) c e) :
    c*N ≤ c*‖Y‖^2/t + ‖X‖*Real.sqrt t*‖D‖ + e := by
  let Z := Yᴴ*Y
  have hz : Z.PosSemidef := posSemidef_conjTranspose_mul_self _
  let P := low hz t
  have hb : t * RCLike.re ((high hz t).trace) ≤ ‖Y‖^2 := by
    have hh := high_trace_le hz t
    unfold Z at hh
    rwa [trace_mul_comm,rect_trace,RCLike.ofReal_re] at hh
  have hp := low_adj hz t
  have hu : Cap t ((Y*P)ᴴ) := by
    unfold Cap P
    rw [conjTranspose_conjTranspose,conjTranspose_mul,hp,← Matrix.mul_assoc,
      Matrix.mul_assoc (low hz t) Yᴴ]
    exact low_cap_one hz t ht.le
  have hv := leftAction ht.le hu Dᴴ
  rw [← conjTranspose_mul,frobenius_norm_conjTranspose,frobenius_norm_conjTranspose] at hv
  have hd : ‖D*(Y*P)‖ ≤ Real.sqrt t * ‖D‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt ht.le]
  have hw := rectBound X (D*(Y*P))ᴴ
  rw [conjTranspose_conjTranspose,frobenius_norm_conjTranspose] at hw
  have hi := hw.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg X))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_assoc] at hi
  have hh := ha P hp (low_idem hz t)
  have he : RCLike.re P.trace = N - RCLike.re (high hz t).trace := by
    rw [show P = 1 - high hz t from rfl,trace_sub,map_sub,trace_one,RCLike.natCast_re]
  rw [he] at hh
  have hj : c*RCLike.re (high hz t).trace ≤ c*‖Y‖^2/t := by
    rw [le_div_iff₀ ht,mul_assoc,mul_comm _ t]
    exact mul_le_mul_of_nonneg_left hb hc
  linarith only [hh,hi,hj]

def action (X : U → I → 𝕜) (Y : V → I → 𝕜) (d : U → V → 𝕜) : Matrix I I 𝕜 :=
  of fun i j => ∑ u, ∑ v, d u v * (X u i * Y v j)

/-- Residual error e is measured by one-sided projection tests. -/
theorem robust (X : U → I → 𝕜) (Y : V → I → 𝕜) (d : U → V → 𝕜) (w : U → V → ℝ)
    (hd : ∀ u v, ‖d u v‖ ≤ w u v)
    (hx : ∀ u, ∑ i, ‖X u i‖^2 ≤ 1) (hy : ∀ v, ∑ i, ‖Y v i‖^2 ≤ 1)
    {c e t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (ha : Reaches (action X Y d) c e) :
    c*N ≤ c*total w/t + Real.sqrt (total w)*Real.sqrt t*Real.sqrt (score w) + e := by
  have hw (u v) := (norm_nonneg _).trans (hd u v)
  let A : Matrix U I 𝕜 := of fun u i => (Real.sqrt (row w u) : 𝕜) * X u i
  let B : Matrix V I 𝕜 := of fun v j => (Real.sqrt (col w v) : 𝕜) * Y v j
  have hA : ‖Aᵀ‖^2 ≤ total w := by
    rw [frobenius_norm_transpose]
    exact rescaled _ _ (fun u => sum_nonneg fun v _ => hw u v) hx
  have hB : ‖B‖^2 ≤ total w := by
    refine le_trans (rescaled (col w) _ (fun v => sum_nonneg fun u _ => hw u v) hy) ?_
    exact le_of_eq sum_comm
  have hi : Aᵀ * link d w * B = action X Y d := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply,action,of_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← restore d w hd u v]
    simp only [A,B,transpose_apply,of_apply]
    ring
  rw [← hi] at ha
  have h₁ := Real.le_sqrt_of_sq_le hA
  have h₂ := Real.le_sqrt_of_sq_le (link_bound d w hd)
  refine (cut _ _ _ hc ht ha).trans ?_
  gcongr

#print axioms cut
#print axioms robust
end
end GrowthSignal
