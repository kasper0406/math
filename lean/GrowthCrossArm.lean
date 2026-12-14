import GrowthCrossPartner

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

private theorem split_sign {b ν w x y f h : ℝ} (hb : 0 ≤ b) (hb' : b ≤ ν)
    (hν : 0 < ν) (hw : 0 ≤ w) (hy : 0 ≤ y) (hs : w+x+y < -(f-b*h)) :
    x < -f ∨ y/ν < h := by
  by_cases hf : x < -f
  · exact Or.inl hf
  right
  have hh : 0 < h := by
    by_contra! hne
    linarith only [hf,hw,hy,hs,mul_nonpos_of_nonneg_of_nonpos hb hne]
  rw [div_lt_iff₀ hν]
  linarith only [hf,hw,hs,mul_le_mul_of_nonneg_right hb' hh.le]

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

/-- An edge uses two original low directions. The third undergoes a single
projection losing less than ν. Either the original test succeeds or the
normalized loss has the opposite sign at a larger threshold. -/
def Arm (H : U) (u ν : ℝ) (t s : τ) : Prop :=
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
  let D := applyP H Z
  let E := unitFactor (Z-D)
  t ≠ s ∧ ‖Z-D‖ < ν ∧
  u < corr X (A s) ∧ u < corr Y (B s) ∧ u < corr D (C s) ∧
  response A B C X Y D u s < -hit X Y D (A s) (B s) (C s) ∧
  (edge A B C P Q R u t s ∨
    (u/ν < corr X (A s) ∧ u/ν < corr Y (B s) ∧ u/ν < corr E (C s) ∧
      response A B C X Y E (u/ν) s < hit X Y E (A s) (B s) (C s)))

omit [Fintype τ] in
theorem arm_of_witness (H : U) {u ν : ℝ} (hu : 0 ≤ u) (hν : 0 < ν)
    (t s : τ) (hne : s ≠ t) :
    let X := direction P (A t)
    let Y := direction Q (B t)
    let Z := direction R (C t)
    let D := applyP H Z
    let E := unitFactor (Z-D)
    ‖Z-D‖ < ν →
    response A B C X Y D u s + response A B C X Y Z u s +
      response A B C X Y E u s < -hit X Y D (A s) (B s) (C s) →
      Arm A B C P Q R H u ν t s := by
  intro X Y Z D E hb hw
  have hd := response_nn A B C X Y D hu s
  have hz := response_nn A B C X Y Z hu s
  have he := response_nn A B C X Y E hu s
  have hh : response A B C X Y D u s < -hit X Y D (A s) (B s) (C s) := by
    linarith only [hw,hz,he]
  obtain ⟨ha,hb',hc⟩ := gain hu (hh.trans_le (neg_le_abs _))
  refine ⟨Ne.symm hne,hb,ha,hb',hc,hh,?_⟩
  rw [hit_split X Y Z D] at hw
  rcases split_sign (norm_nonneg _) hb.le hν hd he hw with h | h
  · obtain ⟨ha',hb'',hc'⟩ := gain hu (h.trans_le (neg_le_abs _))
    exact Or.inl ⟨hne,neg_pos.mp (hz.trans_lt h),ha',hb'',hc',h⟩
  · have hh' : response A B C X Y E (u/ν) s < hit X Y E (A s) (B s) (C s) := by
      refine lt_of_eq_of_lt ?_ h
      unfold response
      ring
    obtain ⟨ha',hb'',hc'⟩ := gain (div_nonneg hu hν.le) (hh'.trans_le (le_abs_self _))
    exact Or.inr ⟨ha',hb'',hc',hh'⟩

#print axioms arm_of_witness
end
end GrowthCross
