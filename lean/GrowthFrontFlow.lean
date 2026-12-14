import GrowthFrontMatch

/-! Symmetric absolute projected overlaps have a uniform row budget. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜

theorem corr_le (D E : M) (hd : ‖D‖ ≤ 1) : corr D E ≤ 1 := by
  let z := (Dᴴ*unitFactor E).trace
  have hh := GrowthCut.trace_bound (star z • Dᴴ) (unitFactor E)
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, norm_smul, norm_star,
    frobenius_norm_conjTranspose] at hh
  change RCLike.re (star z * z) ≤ _ at hh
  rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re] at hh
  change ‖z‖ ≤ 1
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]; norm_num
  apply le_of_mul_le_mul_left _ hz
  rw [sq] at hh
  exact hh.trans ((mul_le_of_le_one_right (by positivity) (unit_le _)).trans
    (mul_le_mul_of_nonneg_left hd hz.le))

def amount (P : U) (D E : M) := ‖((applyP P D)ᴴ * E).trace‖

omit [DecidableEq ι] in
theorem amount_comm (P : U) (hp : Proj P) (D E : M) :
    amount P D E = amount P E D := by
  rw [amount,amount,compression _ hp _ _ (idem P hp.2 D),compression _ hp _ _ (idem P hp.2 E),
    ← norm_star (E:=𝕜) (((applyP P E)ᴴ * applyP P D).trace),← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

theorem amount_eq (P : U) (D E : M) :
    amount P D E = ‖applyP P D‖ * (‖E‖ * corr (direction P D) E) := by
  have he : (‖applyP P D‖ : 𝕜) • direction P D = applyP P D := by
    ext i j
    exact GrowthTurn.restore _ _ _
  rw [amount,← corr_eq,← he,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    norm_mul,norm_star,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [he]

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)

def mass (t : τ) := growth (applyP P (A t)) (applyP Q (B t)) (applyP R (C t))
def flow (t s : τ) :=
  amount P (A t) (A s) * amount Q (B t) (B s) * amount R (C t) (C s)

omit [Fintype τ] [DecidableEq ι] in
theorem flow_symm (hp : Proj P) (hq : Proj Q) (hr : Proj R) (t s : τ) :
    flow A B C P Q R t s = flow A B C P Q R s t := by
  rw [flow,flow,amount_comm P hp,amount_comm Q hq,amount_comm R hr]

omit [Fintype τ] [DecidableEq ι] in
theorem flow_nn (t s : τ) : 0 ≤ flow A B C P Q R t s := by unfold flow amount; positivity

omit [Fintype τ] in
theorem flow_eq (t s : τ) :
    flow A B C P Q R t s = mass A B C P Q R t *
      (growth (A s) (B s) (C s) * (corr (direction P (A t)) (A s) *
       corr (direction Q (B t)) (B s) * corr (direction R (C t)) (C s))) := by
  rw [flow,amount_eq,amount_eq,amount_eq,mass,growth,growth]; ring

omit [Fintype τ] in
theorem flow_diag (hp : Proj P) (hq : Proj Q) (hr : Proj R) (t : τ) :
    flow A B C P Q R t t = mass A B C P Q R t ^ 2 := by
  have hh (S : U) (hs : Proj S) (D : M) : amount S D D = ‖applyP S D‖^2 := by
    rw [amount,compression _ hs _ _ (idem S hs.2 _),trace_mul_comm,square_trace,
      RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]
  rw [flow,hh _ hp,hh _ hq,hh _ hr,mass,growth,mul_pow,mul_pow]


theorem flow_bound (hp : Proj P) (hq : Proj Q) (hr : Proj R) {k : ℝ} (_hk : 0 ≤ k)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (t : τ) :
    ∑ s, flow A B C P Q R t s ≤ k^2 := by
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
  let g (s) := growth (A s) (B s) (C s)
  let a (s) := corr X (A s)
  let b (s) := corr Y (B s)
  let c (s) := corr Z (C s)
  let m := mass A B C P Q R t
  have hm : 0 ≤ m := by unfold m mass growth; positivity
  have ha : ∑ s, g s * (a s)^2 ≤ k := hA X (fixed P hp _) (unit_le _)
  have hb : ∑ s, g s * (b s)^2 ≤ k := by
    simpa only [g,growth,mul_comm,mul_left_comm,mul_assoc,b] using hB Y (fixed Q hq _) (unit_le _)
  have hl : ∑ s, g s*(a s*b s*c s) ≤ k := by
    have hh : ∑ s, g s*(a s*b s*c s) ≤ ∑ s, (g s*(a s)^2+g s*(b s)^2)/2 := by
      refine sum_le_sum fun s _ => ?_
      have hc : a s*b s*c s ≤ a s*b s :=
        mul_le_of_le_one_right (by unfold a b corr; positivity) (corr_le Z _ (unit_le _))
      have he := mul_le_mul_of_nonneg_left
        (show a s*b s*c s ≤ ((a s)^2+(b s)^2)/2 by nlinarith [sq_nonneg (a s-b s)])
        (show 0 ≤ g s by unfold g growth; positivity)
      linarith only [he]
    rw [← sum_div,sum_add_distrib] at hh
    linarith only [ha,hb,hh]
  have hw : ∑ s, flow A B C P Q R t s ≤ m*k := by
    simp only [flow_eq,← mul_sum]
    exact mul_le_mul_of_nonneg_left hl hm
  have hh : m^2 ≤ m*k := by
    rw [show m^2 = flow A B C P Q R t t from (flow_diag _ _ _ _ _ _ hp hq hr t).symm]
    exact (single_le_sum (f:=flow A B C P Q R t) (fun s _ => flow_nn _ _ _ _ _ _ t s)
      (mem_univ t)).trans hw
  nlinarith [sq_nonneg (m-k)]

#print axioms flow_bound
end
end GrowthFront
