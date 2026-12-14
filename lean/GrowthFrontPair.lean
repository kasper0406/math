import GrowthFrontClip

/-! Large residual columns force genuinely negative overlap on all three legs. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

def direction (P : U) (E : M) := unitFactor (applyP P E)
def hit (X Y Z D E F : M) : ℝ :=
  RCLike.re ((column D E F)ᴴ * column X Y Z).trace

omit [DecidableEq ι] in
theorem hit_eq (X Y Z D E F : M) :
    hit X Y Z D E F = RCLike.re (star ((Xᴴ*D).trace * ((Yᴴ*E).trace * (Zᴴ*F).trace))) := by
  have he : ((column X Y Z)ᴴ * column D E F).trace =
      (Xᴴ*D).trace * ((Yᴴ*E).trace * (Zᴴ*F).trace) := by
    have hi (V W : M) : (Vᴴ*W).trace = ∑ i, ∑ j, star (V i j) * W i j := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
      rw [sum_comm]
    rw [hi X,hi Y,hi Z]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Idx,
      Fintype.sum_prod_type,Fintype.sum_unique,column,of_apply,star_mul,Finset.sum_mul]
    simp only [Finset.mul_sum]
    repeat' refine sum_congr rfl fun _ _ => ?_
    ring
  rw [← he,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rfl

theorem corr_eq (D E : M) : ‖(Dᴴ*E).trace‖ = ‖E‖ * corr D E := by
  have he : (‖E‖ : 𝕜) • unitFactor E = E := by
    ext i j
    exact GrowthTurn.restore E i j
  conv_lhs => rw [← he]
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]
  rfl

theorem hit_bound (X Y Z D E F : M) :
    -hit X Y Z D E F ≤ growth D E F * (corr X D * corr Y E * corr Z F) := by
  rw [hit_eq,RCLike.star_def,RCLike.conj_re]
  refine (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (le_of_eq ?_))
  rw [norm_mul,norm_mul,corr_eq,corr_eq,corr_eq,growth]
  ring

theorem fixed (P : U) (hp : Proj P) (X : M) :
    applyP P (direction P X) = direction P X := by
  have hh (w : 𝕜) (D : M) : applyP P (w • D) = w • applyP P D := by
    ext i j
    simp only [applyP,of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  rw [direction,unitFactor,hh,idem P hp.2]

omit [DecidableEq ι] in
theorem compression (P : U) (hp : Proj P) (X E : M) (hx : applyP P X = X) :
    (Xᴴ * E).trace = (Xᴴ * applyP P E).trace := by
  have hh (D : M) : (Xᴴ * D).trace =
      ((GrowthSpreadNext.vec X)ᴴ * GrowthSpreadNext.vec D).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
      Fintype.sum_unique,GrowthSpreadNext.vec,of_apply]
    rw [sum_comm]
  have hv (D : M) : GrowthSpreadNext.vec (applyP P D) = P * GrowthSpreadNext.vec D := by ext; rfl
  have he := congrArg conjTranspose (hv X)
  rw [hx,conjTranspose_mul,hp.1] at he
  rw [hh,hh,hv,← Matrix.mul_assoc,← he]

theorem dot_self (P : U) (hp : Proj P) (X : M) :
    ((direction P X)ᴴ * X).trace = (‖applyP P X‖ : 𝕜) := by
  rw [compression _ hp _ _ (fixed _ hp _),direction,unitFactor,conjTranspose_smul,
    Matrix.smul_mul, trace_smul,smul_eq_mul,trace_mul_comm,square_trace,
    RCLike.star_def,map_inv₀,RCLike.conj_ofReal, RCLike.ofReal_pow]
  generalize (‖applyP P X‖ : 𝕜) = w
  by_cases hw : w = 0
  · simp [hw]
  rw [sq,← mul_assoc,inv_mul_cancel₀ hw,one_mul]

theorem hit_self (P Q R : U) (hp : Proj P) (hq : Proj Q) (hr : Proj R) (D E F : M) :
    hit (direction P D) (direction Q E) (direction R F) D E F =
      growth (applyP P D) (applyP Q E) (applyP R F) := by
  rw [hit_eq,dot_self P hp,dot_self Q hq,dot_self R hr,RCLike.star_def,RCLike.conj_re,
    ← RCLike.ofReal_mul,← RCLike.ofReal_mul,RCLike.ofReal_re,growth,mul_assoc]


private theorem small {x y z u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hh : ¬ (u < x ∧ u < y ∧ u < z)) :
    x*y*z ≤ u*(x^2 + y^2 + z^2) := by
  by_cases ha : x ≤ u
  · have hs : y*z ≤ x^2 + y^2 + z^2 := by nlinarith [sq_nonneg (y-z)]
    rw [mul_assoc]
    exact mul_le_mul ha hs (by positivity) hu
  by_cases hb : y ≤ u
  · have hs : x*z ≤ x^2 + y^2 + z^2 := by nlinarith [sq_nonneg (x-z)]
    rw [mul_comm x,mul_assoc]
    exact mul_le_mul hb hs (by positivity) hu
  have hc : z ≤ u := le_of_not_gt fun h => hh ⟨lt_of_not_ge ha,lt_of_not_ge hb,h⟩
  have hs : x*y ≤ x^2 + y^2 + z^2 := by nlinarith [sq_nonneg (x-y)]
  rw [mul_comm _ z]
  exact mul_le_mul hc hs (by positivity) hu

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)

theorem partner (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u : ℝ} (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (t : τ)
    (ht : 1+3*u*k < growth (applyP P (A t)) (applyP Q (B t)) (applyP R (C t))) :
    let X := direction P (A t)
    let Y := direction Q (B t)
    let Z := direction R (C t)
    ∃ s, s ≠ t ∧ hit X Y Z (A s) (B s) (C s) < 0 ∧
      u < corr X (A s) ∧ u < corr Y (B s) ∧ u < corr Z (C s) := by
  intro X Y Z
  let f (s) := hit X Y Z (A s) (B s) (C s)
  let g (s) := growth (A s) (B s) (C s)
  let a (s) := corr X (A s)
  let b (s) := corr Y (B s)
  let c (s) := corr Z (C s)
  have he : f t = growth (applyP P (A t)) (applyP Q (B t)) (applyP R (C t)) :=
    hit_self _ _ _ hp hq hr _ _ _
  have hx : ‖X‖ ≤ 1 := unit_le _
  have hy : ‖Y‖ ≤ 1 := unit_le _
  have hz : ‖Z‖ ≤ 1 := unit_le _
  have hs : ∑ s, f s ≤ 1 := by
    unfold f hit
    rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,← conjTranspose_sum,col_trace A B C hid]
    refine (GrowthCut.tri _ _ _).trans ?_
    calc
      _ ≤ 1 * 1 * (1:ℝ) := by gcongr
      _ = 1 := by norm_num
  have ha : ∑ s, g s * (a s)^2 ≤ k := hA X (fixed P hp _) hx
  have hb : ∑ s, g s * (b s)^2 ≤ k := by
    simpa only [g,growth,mul_comm,mul_left_comm,mul_assoc,b] using hB Y (fixed Q hq _) hy
  have hc : ∑ s, g s * (c s)^2 ≤ k := by
    simpa only [g,growth,mul_comm,mul_left_comm,mul_assoc,c] using hC Z (fixed R hr _) hz
  let w (s) := u * (g s*(a s)^2 + g s*(b s)^2 + g s*(c s)^2)
  have hw (s) : 0 ≤ w s := by unfold w g growth; positivity
  by_contra! h
  have hn (s) : 0 ≤ f s + w s := by
    by_cases hn : 0 ≤ f s
    · exact add_nonneg hn (hw s)
    have hne : s ≠ t := by
      intro hst
      subst s
      rw [he] at hn
      unfold growth at hn
      exact hn (by positivity)
    have hsmall : ¬(u < a s ∧ u < b s ∧ u < c s) := by
      rintro ⟨ha',hb',hc'⟩
      exact (h s hne (lt_of_not_ge hn) ha' hb').not_gt hc'
    rw [add_comm,← neg_le_iff_add_nonneg]
    refine (hit_bound X Y Z (A s) (B s) (C s)).trans ?_
    have hl := mul_le_mul_of_nonneg_left (small (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hu hsmall) (show 0 ≤ g s by unfold g growth; positivity)
    change g s * (a s * b s * c s) ≤ w s
    refine hl.trans (le_of_eq ?_)
    unfold w a b c corr
    ring
  have low := (le_add_of_nonneg_right (a:=f t) (hw t)).trans
    (single_le_sum (f:=fun s => f s + w s) (fun s _ => hn s) (mem_univ t))
  rw [he,sum_add_distrib] at low
  simp only [w,← Finset.mul_sum,sum_add_distrib] at low
  linarith only [low,hs,ht,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_left hc hu]

#print axioms partner
end
end GrowthFront
