import GrowthDual
import Mathlib.Tactic.Module

/-! A two-dimensional obstruction to a uniform pointwise spectral test.
The statements below take the Gram identities in the distinguished
two-dimensional subspace as hypotheses. -/
namespace GrowthDual
open Matrix GrowthSpectral
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {τ : Type*} [Fintype τ] [DecidableEq τ]
  {G : Matrix τ τ 𝕜} (hz : G.PosSemidef)

omit [DecidableEq τ] in
private theorem projected_inner (P : Matrix τ τ 𝕜) (hp : Pᴴ=P) (hi : P*P=P)
    (x : Matrix τ Unit 𝕜) :
    RCLike.re (xᴴ*(P*x)).trace = ‖P*x‖^2 := by
  rw [← trace_energy,conjTranspose_mul,hp,Matrix.mul_assoc,← Matrix.mul_assoc P P,hi]

theorem low_mem (s a : ℝ) (ha : a < s) (x : Matrix τ Unit 𝕜)
    (hx : G*x = (a:𝕜) • x) : low hz s * x = x := by
  have h := (RCLike.nonneg_iff.mp
    ((excess_psd hz s).conjTranspose_mul_mul_same x).trace_nonneg).1
  rw [excess_eq,Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hx,
    Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,map_sub,RCLike.re_ofReal_mul,
    RCLike.re_ofReal_mul,projected_inner _ (high_adj hz s) (high_idem hz s) x] at h
  have he : high hz s * x = 0 := by
    by_contra hn
    linarith only [h, mul_pos (sub_pos.mpr ha) (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  rw [low,Matrix.sub_mul,Matrix.one_mul,he,sub_zero]

theorem low_kill (s a : ℝ) (ha : s < a) (x : Matrix τ Unit 𝕜)
    (hx : G*x = (a:𝕜) • x) : low hz s * x = 0 := by
  have he := (excess_psd hz s).isHermitian.eq
  rw [excess_eq,conjTranspose_sub,conjTranspose_mul,high_adj,hz.isHermitian.eq,
    conjTranspose_smul, high_adj,RCLike.star_def,RCLike.conj_ofReal,sub_left_inj] at he
  have hc : G*low hz s = low hz s*G := by
    rw [low,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,he]
  have hcap := low_cap hz s
  rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc (low hz s),low_idem] at hcap
  have h := (RCLike.nonneg_iff.mp (hcap.conjTranspose_mul_mul_same x).trace_nonneg).1
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hx,
    Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,map_sub,RCLike.re_ofReal_mul,
    RCLike.re_ofReal_mul,projected_inner _ (low_adj hz s) (low_idem hz s) x] at h
  by_contra hn
  linarith only [h, mul_pos (sub_pos.mpr ha) (sq_pos_of_pos (norm_pos_iff.mpr hn))]

private theorem roots (r : ℝ) (hr : 5 ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ a < 1/r ∧ 1 < b ∧ a+b=(r+3)/2 ∧ a*b=1/2 := by
  have hp : 0 < r := by linarith
  let f (z : ℝ) := 2*z^2-(r+3)*z+1
  have hn : f (1/r) < 0 := by
    unfold f
    field_simp
    linarith
  obtain ⟨a,⟨ha,hb⟩,he⟩ := intermediate_value_Ioo' (show 0 ≤ 1/r by positivity)
    (show ContinuousOn f _ by unfold f; fun_prop) ⟨hn,by unfold f; norm_num⟩
  have ha' := hb.trans (show 1/r < 1 by rw [div_lt_iff₀ hp]; linarith)
  unfold f at he
  exact ⟨a,(r+3)/2-a,ha,hb,by linarith, by ring, by linarith⟩

/-- The diagonal sign construction has a negative distinguished atom e.
The two Gram moments force a positive response at that same label after
the large eigenvalue has been removed. -/
theorem obstruction (r s : ℝ) (hr : 5 ≤ r) (hs : 1/r ≤ s) (hs' : s ≤ 1)
    (e b : Matrix τ Unit 𝕜)
    (hG : G*(G*e) = (((r+3)/2 : ℝ) : 𝕜) • (G*e) - ((1/2 : ℝ) : 𝕜) • e)
    (hb : RCLike.re (eᴴ*b).trace = -1)
    (hb' : RCLike.re ((G*e)ᴴ*b).trace = -(r+1)) :
    1/2 ≤ RCLike.re (eᴴ * (low hz s * b)).trace := by
  obtain ⟨a,d,ha,ha',hd,had,hprod⟩ := roots r hr
  rw [← had,← hprod,RCLike.ofReal_add,RCLike.ofReal_mul] at hG
  have he1 : G*((d:𝕜) • e - G*e) = (a:𝕜) • ((d:𝕜) • e - G*e) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hG]
    module
  have he2 : G*(G*e - (a:𝕜) • e) = (d:𝕜) • (G*e - (a:𝕜) • e) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hG]
    module
  have hp := low_mem hz s a (ha'.trans_le hs) _ he1
  have hq := low_kill hz s d (hs'.trans_lt hd) _ he2
  have he : (((d-a : ℝ) : 𝕜) • (low hz s * e)) = (d:𝕜) • e - G*e := by
    rw [← Matrix.mul_smul, RCLike.ofReal_sub,sub_smul]
    calc
      _ = low hz s * (((d:𝕜) • e - G*e) + (G*e - (a:𝕜) • e)) := by
        rw [sub_add_sub_cancel]
      _ = _ := by rw [Matrix.mul_add,hp,hq,add_zero]
  have htr := congrArg (fun z => RCLike.re (zᴴ*b).trace) he
  rw [conjTranspose_smul,conjTranspose_mul,low_adj,conjTranspose_sub,conjTranspose_smul,
    RCLike.star_def,RCLike.conj_ofReal,RCLike.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,
    trace_smul,trace_sub,trace_smul,smul_eq_mul,smul_eq_mul,map_sub,
    RCLike.re_ofReal_mul,RCLike.re_ofReal_mul,hb,hb'] at htr
  apply le_of_mul_le_mul_left _ (show 0 < d-a by linarith)
  linarith only [htr,hr,ha,had]

def basisLabel (t : τ) : Matrix τ Unit 𝕜 :=
  Matrix.of fun i _ => if i=t then 1 else 0

/-- A coordinate version using the small-eigenvalue part of the Gram
response. Only two powers of the Gram matrix need to be tested. -/
theorem peak_obstruction (r s : ℝ) (hr : 5 ≤ r) (hs : 1/r ≤ s) (hs' : s ≤ 1)
    (t : τ) (b : Matrix τ Unit 𝕜)
    (hG : G*(G*basisLabel (𝕜:=𝕜) t) = (((r+3)/2 : ℝ) : 𝕜) • (G*basisLabel (𝕜:=𝕜) t) -
      ((1/2 : ℝ) : 𝕜) • basisLabel (𝕜:=𝕜) t)
    (hb : RCLike.re (b t ()) = -1)
    (hb' : RCLike.re ((G*b) t ()) = -(r+1)) :
    1/2 ≤ RCLike.re ((low hz s * b) t ()) := by
  have he (z : Matrix τ Unit 𝕜) : ((basisLabel (𝕜:=𝕜) t)ᴴ*z).trace = z t () := by
    simp [basisLabel,Matrix.trace,Matrix.mul_apply,ite_mul]
  rw [← he (low hz s * b)]
  refine obstruction hz r s hr hs hs' _ _ hG (by rwa [he]) ?_
  rwa [conjTranspose_mul,hz.isHermitian.eq,Matrix.mul_assoc,he]

#print axioms low_mem
#print axioms low_kill
#print axioms obstruction
#print axioms peak_obstruction
end
end GrowthDual
