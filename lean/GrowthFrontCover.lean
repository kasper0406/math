import GrowthFrontFlow

/-! Vertex covers for strongly correlated negative pairs. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

private theorem upper {x y z u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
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

def edge (u : ℝ) (t s : τ) :=
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
  s ≠ t ∧ hit X Y Z (A s) (B s) (C s) < 0 ∧
    u < corr X (A s) ∧ u < corr Y (B s) ∧ u < corr Z (C s) ∧
    u*growth (A s) (B s) (C s) *
      (corr X (A s)^2 + corr Y (B s)^2 + corr Z (C s)^2) < -hit X Y Z (A s) (B s) (C s)

private theorem product_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1) :
    3*(a*b*c) ≤ a^2+b^2+c^2 := by
  nlinarith only [mul_le_of_le_one_left (mul_nonneg hb hc) ha',
    mul_le_of_le_one_left (mul_nonneg ha hc) hb',
    mul_le_of_le_one_left (mul_nonneg ha hb) hc',
    sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

omit [Fintype τ] in
theorem edge_amplitude {t s : τ} {u : ℝ} (hu : 0 ≤ u) (h : edge A B C P Q R u t s) :
    let X := direction P (A t)
    let Y := direction Q (B t)
    let Z := direction R (C t)
    let g := growth (A s) (B s) (C s)
    let f := hit X Y Z (A s) (B s) (C s)
    3*u^3*g < -f ∧
    3*u*g*(corr X (A s)*corr Y (B s)*corr Z (C s)) < -f := by
  intro X Y Z g f
  obtain ⟨_,_,ha,hb,hc,hw⟩ := h
  have hg : 0 ≤ g := by unfold g growth; positivity
  let a := corr X (A s)
  let b := corr Y (B s)
  let c := corr Z (C s)
  have he : u*g*(a^2+b^2+c^2) < -f := hw
  have h₁ := pow_le_pow_left₀ hu (show u ≤ a from ha.le) 2
  have h₂ := pow_le_pow_left₀ hu (show u ≤ b from hb.le) 2
  have h₃ := pow_le_pow_left₀ hu (show u ≤ c from hc.le) 2
  have hp : 3*(a*b*c) ≤ a^2+b^2+c^2 :=
    product_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (corr_le _ _ (unit_le _)) (corr_le _ _ (unit_le _)) (corr_le _ _ (unit_le _))
  constructor
  · have hh : 3*u^2 ≤ a^2+b^2+c^2 := by linarith only [h₁,h₂,h₃]
    linarith only [he,mul_le_mul_of_nonneg_left hh (mul_nonneg hu hg)]
  · change 3*u*g*(a*b*c) < -f
    linarith only [he,mul_le_mul_of_nonneg_left hp (mul_nonneg hu hg)]

theorem pressure (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u : ℝ} (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (J : Finset τ) (t : τ) (h : ∀ s, s ∉ J → ¬edge A B C P Q R u t s) :
    mass A B C P Q R t * (mass A B C P Q R t - 1 - 3*u*k) ≤
      ∑ s ∈ J, flow A B C P Q R t s := by
  classical
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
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
  let r' (s) := g s*(a s*b s*c s)
  let extra (s) := if s ∈ J then r' s else 0
  have he' (s) : 0 ≤ extra s := by unfold extra r' g growth a b c corr; split <;> positivity
  have hn (s) : 0 ≤ f s + w s + extra s := by
    by_cases hj : s ∈ J
    · have hhit : -f s ≤ r' s := hit_bound _ _ _ _ _ _
      rw [show extra s = r' s by simp [extra,hj]]
      linarith only [hhit,hw s]
    apply add_nonneg _ (he' s)
    by_cases hn : 0 ≤ f s
    · exact add_nonneg hn (hw s)
    have hne : s ≠ t := by
      intro hst
      subst s
      rw [he] at hn
      unfold growth at hn
      exact hn (by positivity)
    by_cases hw' : w s < -f s
    swap
    · linarith only [hw']
    have hsmall : ¬(u < a s ∧ u < b s ∧ u < c s) := by
      rintro ⟨ha',hb',hc'⟩
      refine h s hj ⟨hne,lt_of_not_ge hn,ha',hb',hc',?_⟩
      change u*g s * (a s^2+b s^2+c s^2) < -f s
      unfold w at hw'
      linarith only [hw']
    rw [add_comm,← neg_le_iff_add_nonneg]
    refine (hit_bound X Y Z (A s) (B s) (C s)).trans ?_
    have hl := mul_le_mul_of_nonneg_left (upper (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hu hsmall) (show 0 ≤ g s by unfold g growth; positivity)
    change g s * (a s * b s * c s) ≤ w s
    refine hl.trans (le_of_eq ?_)
    unfold w a b c corr
    ring
  have low := ((le_add_of_nonneg_right (a:=f t) (hw t)).trans
    (le_add_of_nonneg_right (he' t))).trans
    (single_le_sum (f:=fun s => f s + w s + extra s) (fun s _ => hn s) (mem_univ t))
  rw [he,sum_add_distrib,sum_add_distrib] at low
  simp only [w,← Finset.mul_sum,sum_add_distrib] at low
  have hi : ∑ s, extra s = ∑ s ∈ J, r' s := by
    simp only [extra,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hh : mass A B C P Q R t - 1 - 3*u*k ≤ ∑ s ∈ J, r' s := by
    unfold mass
    linarith only [low,hs,hi,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hu,
      mul_le_mul_of_nonneg_left hc hu]
  simp only [flow_eq,← mul_sum]
  exact mul_le_mul_of_nonneg_left hh (by unfold mass growth; positivity)

def value (t : τ) :=
  RCLike.re (term (applyP P (A t)) (applyP Q (B t)) (applyP R (C t))).trace

def strong (c d u : ℝ) (t s : τ) :=
  d + c*growth (A t) (B t) (C t) < value A B C P Q R t ∧ edge A B C P Q R u t s

theorem cover (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 ≤ c) (hd : 1+3*u*k ≤ d)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (J : Finset τ) (h : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s) :
    (d-1-3*u*k)*(score A B C P Q R - d*r - c*(∑ t, growth (A t) (B t) (C t))) ≤
      J.card*k^2 := by
  let z := d-1-3*u*k
  let g (t) := growth (A t) (B t) (C t)
  let v := value A B C P Q R
  let m := mass A B C P Q R
  have hz : 0 ≤ z := by unfold z; linarith
  have hd0 : 0 ≤ d := (show 0 ≤ 1+3*u*k by positivity).trans hd
  have he (t) : z*(v t-d-c*g t) ≤ ∑ s ∈ J, flow A B C P Q R t s := by
    have hg : 0 ≤ c*g t := by unfold g growth; positivity
    by_cases hw : d+c*g t < v t
    · have hv : v t ≤ m t := GrowthCut.tri _ _ _
      have hm : 0 ≤ m t := by unfold m mass growth; positivity
      have hh := mul_le_mul_of_nonneg_left (show v t-d-c*g t ≤ m t by linarith) hz
      by_cases hj : t ∈ J
      · have hu' : z ≤ m t := by unfold z; nlinarith
        refine hh.trans ((mul_le_mul_of_nonneg_right hu' hm).trans ?_)
        rw [← sq,show m t^2 = flow A B C P Q R t t from (flow_diag _ _ _ _ _ _ hp hq hr t).symm]
        exact single_le_sum (f:=flow A B C P Q R t) (fun s _ => flow_nn _ _ _ _ _ _ t s) hj
      · have ha : z ≤ m t-1-3*u*k := by unfold z; linarith
        refine hh.trans ((mul_le_mul_of_nonneg_right ha hm).trans ?_)
        rw [mul_comm]
        exact pressure A B C P Q R hid hp hq hr hu hA hB hC J t
          (fun s hs hed => h t hj s hs ⟨hw,hed⟩)
    · exact (mul_nonpos_of_nonneg_of_nonpos hz (by linarith)).trans
        (sum_nonneg fun s _ => flow_nn _ _ _ _ _ _ t s)
  have hh := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_comm r, sum_comm] at hh
  refine hh.trans ?_
  have hrow (s) : ∑ t, flow A B C P Q R t s ≤ k^2 := by
    simp_rw [flow_symm A B C P Q R hp hq hr _ s]
    exact flow_bound _ _ _ _ _ _ hp hq hr hk hA hB s
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=J) (fun s _ => hrow s)

#print axioms edge_amplitude
#print axioms pressure
#print axioms cover
end
end GrowthFront
