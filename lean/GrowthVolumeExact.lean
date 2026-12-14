import GrowthVolumeMax
import GrowthCrossSigned

/-! A common large set whose coefficients on each of the three legs
stay separated even from all the other selected columns together. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable [Fintype τ] (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "R" => (Fintype.card τ:ℝ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "Γ" => (∑ t, g t)

def scaled (d c : ℝ) (t : τ) : M :=
  (((↑(d+c*g t)) : 𝕜)⁻¹) • A t

omit [Fintype τ] in
theorem scaling (P : U) {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (t : τ) :
    ‖applyP P (scaled A B C d c t)‖ = (d+c*g t)⁻¹ * ‖applyP P (A t)‖ := by
  have ht : 0 < d+c*g t := by unfold growth; positivity
  rw [scaled,GrowthCross.proj_smul,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos ht]

include hid in
theorem supply {m : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hs : d*R+c*Γ < n*(n^2-3*m)) :
    Supply (scaled A B C d c) B C (fun _ => True) 1 (m+1) := by
  intro k hk f hf
  let F := scaled A B C d c
  obtain ⟨hu,hv,hw⟩ := (pos F B C f).mp hf
  obtain ⟨hp,ht,_⟩ := clean F f hu
  obtain ⟨hq,hr,_⟩ := clean B f hv
  obtain ⟨hz,he,_⟩ := clean C f hw
  have h : d*R+c*Γ < n * (RCLike.re (away F f).trace + RCLike.re (away B f).trace +
      RCLike.re (away C f).trace - 2*n^2) := by
    rw [ht,hr,he,Fintype.card_fin]
    apply hs.trans_le
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt_succ hk)])
      (by positivity)
  obtain ⟨t,ht',_⟩ := GrowthFront.step A B C _ _ _ hid hp hq hz hc hd.le h
  have h₀ : 0 < d+c*g t := by unfold growth; positivity
  refine ⟨t,trivial,?_⟩
  rw [lengths,scaling _ _ _ _ hd hc, mul_assoc (d+c*g t)⁻¹,mul_assoc (d+c*g t)⁻¹,
    one_lt_inv_mul₀ h₀]
  exact ht'.trans_le (GrowthCut.tri _ _ _)

def Excludes (P : U) (F : τ → M) {m : ℕ} (f : Fin (m+1) → τ) (i : Fin (m+1)) :=
  Proj P ∧ ∀ j, j ≠ i → applyP P (F (f j)) = 0

omit [Fintype τ] in
theorem clean_other (F : τ → M) {m : ℕ} (f : Fin (m+1) → τ)
    (h : 0 < sqvol F f) (i : Fin (m+1)) :
    Excludes (away F (f ∘ i.succAbove)) F f i := by
  obtain ⟨hp,_,hz⟩ := clean F _ (sqvol_inj F f h _ i.succAbove_right_injective)
  refine ⟨hp,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  exact hz k

include hid in
theorem robust {m : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hs : d*R+c*Γ < n*(n^2-3*m)) :
    ∃ f : Fin (m+1) → τ, ∀ i, ∃ P Q H : U,
      Excludes P A f i ∧ Excludes Q B f i ∧ Excludes H C f i ∧
      d+c*g (f i) < ‖applyP P (A (f i))‖ * ‖applyP Q (B (f i))‖ * ‖applyP H (C (f i))‖ := by
  let F := scaled A B C d c
  obtain ⟨f,_,hf,hs'⟩ := select F B C (fun _ => True) 1 zero_lt_one
    (supply A B C hid hd hc hs)
  obtain ⟨hu,hv,hw⟩ := (pos F B C f).mp hf
  refine ⟨f,fun i => ?_⟩
  let P := away F (f ∘ i.succAbove)
  obtain ⟨hp,hp'⟩ := clean_other F f hu i
  have h₀ (t) : 0 < d+c*g t := by unfold growth; positivity
  refine ⟨P,_,_,⟨hp,?_⟩,clean_other B f hv i,clean_other C f hw i,?_⟩
  · intro j hj
    have hh := hp' j hj
    apply norm_eq_zero.mp
    have he := congrArg norm hh
    unfold F at he
    rw [scaling _ _ _ _ hd hc,norm_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (h₀ _).ne')
  · have hh := hs' i
    unfold F at hh
    rw [lengths,scaling _ _ _ _ hd hc, mul_assoc (d+c*g (f i))⁻¹,mul_assoc (d+c*g (f i))⁻¹,
      one_lt_inv_mul₀ (h₀ _)] at hh
    exact hh

#print axioms robust

end
end GrowthVolume
