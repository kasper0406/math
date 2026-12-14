import GrowthCrossFind

/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

omit [Fintype τ] in
theorem arm_out {u ν : ℝ} (hu : 0 ≤ u) (H : U) (hh : Proj H) (hr : Proj R) (hrh : R*H=H)
    {t s : τ} (h : Arm A B C P Q R H u ν t s) :
    applyP H (C t) ≠ 0 ∧ applyP H (C s) ≠ 0 := by
  let Z := direction R (C t)
  let D := applyP H Z
  have hd : u < corr D (C s) := h.2.2.2.2.1
  constructor
  · intro ht
    have hhr : H*R=H := by simpa only [conjTranspose_mul,hr.1,hh.1] using congrArg conjTranspose hrh
    have he : D = 0 := by
      unfold D Z direction unitFactor
      rw [proj_smul,compose,hhr,ht,smul_zero]
    rw [corr,he,conjTranspose_zero,Matrix.zero_mul,trace_zero,norm_zero] at hd
    exact hd.not_ge hu
  · intro hs
    have hD : applyP H D = D := idem _ hh.2 _
    rw [corr,compression _ hh _ _ hD,unitFactor,proj_smul,hs,smul_zero,Matrix.mul_zero,
      trace_zero,norm_zero] at hd
    exact hd.not_ge hu

/-- Partners may coincide with one another, but all differ from the center. -/
def Fork (c d u ν : ℝ) (J : Finset τ) (f : Fin 4 → τ) : Prop :=
  (∀ i, f i ∉ J) ∧ d+c*g (f 0) < v (f 0) ∧
  ∃ L N H : U, Proj L ∧ Proj N ∧ Proj H ∧ P*L=L ∧ Q*N=N ∧ R*H=H ∧
    (∀ i ∈ J, applyP L (A i)=0 ∧ applyP N (B i)=0 ∧ applyP H (C i)=0) ∧
    Arm A B C P Q R H u ν (f 0) (f 1) ∧
    Arm B C A Q R P L u ν (f 0) (f 2) ∧
    Arm C A B R P Q N u ν (f 0) (f 3)

omit [Fintype τ] [DecidableEq ι] in
theorem rot_value (t : τ) :
    v t = value B C A Q R P t := by
  rw [value,value,term_trace,term_trace,trace_mul_comm,Matrix.mul_assoc]

theorem pick (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d ν : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 < c)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hd : 1+9*u*k ≤ d/4)
    (ha : GrowthLow.Cap k (P*factors A B C)) (hb : GrowthLow.Cap k (Q*factors B C A))
    (he : GrowthLow.Cap k (R*factors C A B))
    (J : Finset τ) (h : 3*k*J.card < (c*ν)^2*(score A B C P Q R - d*r - c*(∑ t, g t))) :
    ∃ f, Fork A B C P Q R c d u ν J f := by
  let F (i : J) := A i
  let G (i : J) := B i
  let O (i : J) := C i
  have hd₀ : 0 ≤ d := by linarith only [hd,mul_nonneg hu hk]
  obtain ⟨t,L,N,H,hL,hN,hH,hpl,hqn,hrh,hkill,ht,h₁,h₂,h₃⟩ :=
    choice A B C P Q R F G O hk hc.le hd₀ (mul_pos hc hν) hp hq hr ha hb he
      (by rw [Fintype.card_coe]; exact h)
  have hA := clip_bound A B C P P hp.1 hp.2 hp.1 hk ha
  have hB := clip_bound B C A Q Q hq.1 hq.2 hq.1 hk hb
  have hC := clip_bound C A B R R hr.1 hr.2 hr.1 hk he
  have ht' : d+c*growth (B t) (C t) (A t) < value B C A Q R P t := by
    rw [rot_value] at ht
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using ht
  have ht'' : d+c*growth (C t) (A t) (B t) < value C A B R P Q t := by
    rw [rot_value] at ht'
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using ht'
  have hid' := GrowthFront.rotate A B C hid
  have hid'' := GrowthFront.rotate B C A hid'
  obtain ⟨x,hx⟩ := find A B C P Q R hid hp hq hr hk hu hc.le hν hν' hd hA hB hC H hH hrh t ht h₃
  obtain ⟨y,hy⟩ := find B C A Q R P hid' hq hr hp hk hu hc.le hν hν' hd hB hC hA L hL hpl t ht' h₁
  obtain ⟨z,hz⟩ := find C A B R P Q hid'' hr hp hq hk hu hc.le hν hν' hd hC hA hB N hN hqn t ht'' h₂
  have htx := arm_out A B C P Q R hu H hH hr hrh hx
  have hty := arm_out B C A Q R P hu L hL hp hpl hy
  have htz := arm_out C A B R P Q hu N hN hq hqn hz
  have hh (i : τ) (hi : i ∈ J) : applyP L (A i)=0 ∧ applyP N (B i)=0 ∧ applyP H (C i)=0 :=
    hkill ⟨i,hi⟩
  refine ⟨![t,x,y,z],?_,ht,L,N,H,hL,hN,hH,hpl,hqn,hrh,hh,hx,hy,hz⟩
  intro i
  refine Fin.cases (fun ht => htx.1 (hh t ht).2.2) (fun j => ?_) i
  refine Fin.cases (fun ht => htx.2 (hh x ht).2.2) (fun j => ?_) j
  refine Fin.cases (fun ht => hty.2 (hh y ht).1) (fun j => ?_) j
  exact Fin.cases (fun ht => htz.2 (hh z ht).2.1) (fun i => Fin.elim0 i) j

#print axioms pick
end
end GrowthCross
