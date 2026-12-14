import GrowthChainAvoid

/-! Selection against arbitrary previously occupied coefficient directions. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthRepair GrowthDual Finset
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
theorem value_le (hp : Proj P) (hq : Proj Q) (hr : Proj R) (t : τ) :
    v t ≤ g t := by
  refine (GrowthCut.tri _ _ _).trans ?_
  have h₁ := contract _ hp.1 hp.2 (A t)
  have h₂ := contract _ hq.1 hq.2 (B t)
  have h₃ := contract _ hr.1 hr.2 (C t)
  dsimp only [growth]
  gcongr

omit [Fintype τ] in
theorem large (_hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {t : τ} {c : ℝ} (h : c*g t < v t) :
    c < ‖applyP P (unitFactor (A t))‖ := by
  have he : (‖A t‖ : 𝕜) • applyP P (unitFactor (A t)) = applyP P (A t) := by
    ext i j
    simp only [applyP,of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_left_comm,GrowthTurn.restore]
  have hw := h.trans_le (GrowthCut.tri _ _ _)
  rw [← he,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hw
  by_contra! hne
  refine hw.not_ge ?_
  calc
    _ ≤ ‖A t‖ * ‖applyP P (unitFactor (A t))‖ * ‖B t‖ * ‖C t‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (contract _ hq.1 hq.2 _) (by positivity))
        (contract _ hr.1 hr.2 _) (by positivity) (by positivity)
    _ = ‖applyP P (unitFactor (A t))‖ * g t := by dsimp only [growth]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hne (by unfold growth; positivity)

theorem choice {I : Type} [Fintype I] (D E F : I → M) {k c d η : ℝ}
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d) (hη : 0 < η)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    (hA : GrowthLow.Cap k (P*factors A B C)) (hB : GrowthLow.Cap k (Q*factors B C A))
    (hC : GrowthLow.Cap k (R*factors C A B))
    (h : 3*k*Fintype.card I < η^2*(score A B C P Q R - d*r - c*(∑ t, g t))) :
    ∃ (t : τ) (L N H : U),
      Proj L ∧ Proj N ∧ Proj H ∧ P*L=L ∧ Q*N=N ∧ R*H=H ∧
      (∀ i, applyP L (D i)=0 ∧ applyP N (E i)=0 ∧ applyP H (F i)=0) ∧
      d+c*g t < v t ∧ dev P L (A t)<η ∧ dev Q N (B t)<η ∧ dev R H (C t)<η := by
  obtain ⟨L,hL,hpl,hD,ha⟩ := avoid A B C P D hk hp hA
  obtain ⟨N,hN,hqn,hE,hb⟩ := avoid B C A Q E hk hq hB
  obtain ⟨H,hH,hrh,hF,hh⟩ := avoid C A B R F hk hr hC
  let a t := dev P L (A t)
  let b t := dev Q N (B t)
  let e t := dev R H (C t)
  have h₁ : ∑ t, g t * (a t)^2 ≤ k*Fintype.card I := ha
  have h₂ : ∑ t, g t * (b t)^2 ≤ k*Fintype.card I := by
    simpa only [growth,b,mul_comm,mul_left_comm,mul_assoc] using hb
  have h₃ : ∑ t, g t * (e t)^2 ≤ k*Fintype.card I := by
    simpa only [growth,e,mul_comm,mul_left_comm,mul_assoc] using hh
  have hw : ∃ t, g t*(a t^2+b t^2+e t^2) < η^2*(v t-d-c*g t) := by
    by_contra! he
    have hl := sum_le_sum (s:=univ) (fun t _ => he t)
    simp only [mul_add,sum_add_distrib] at hl
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      mul_comm r] at hl
    have hv : (∑ t, v t) = score A B C P Q R := rfl
    rw [hv] at hl
    linarith only [h,hl,h₁,h₂,h₃]
  obtain ⟨t,ht⟩ := hw
  have hg : 0 ≤ g t := by unfold growth; positivity
  have hv : d+c*g t < v t := by
    by_contra! hne
    exact ht.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity))
  have hs : a t^2+b t^2+e t^2 < η^2 := by
    by_contra! hne
    have hh := value_le A B C P Q R hp hq hr t
    have h₀ : v t-d-c*g t ≤ g t := by linarith only [hh,hd,mul_nonneg hc hg]
    exact ht.not_ge ((mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hne hg)))
  refine ⟨t,L,N,H,hL,hN,hH,hpl,hqn,hrh,fun i => ⟨hD i,hE i,hF i⟩,hv,?_,?_,?_⟩
  · change a t < η
    nlinarith [sq_nonneg (b t),sq_nonneg (e t)]
  · change b t < η
    nlinarith [sq_nonneg (a t),sq_nonneg (e t)]
  · change e t < η
    nlinarith [sq_nonneg (a t),sq_nonneg (b t)]

#print axioms choice
end
end GrowthChain
