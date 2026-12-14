import GrowthFrontFixed

/-! Eliminating the free parameters in the fixed projection theorem. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)


/-- The projections and the thresholds can be chosen from a growth budget
G. All eligible matching sizes then work with this same choice. -/
theorem budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G : ℝ} (hG : 0 < G) (hg : γ ≤ G) (hr : 0 < r) (hs : 32*r ≤ n^3) :
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*(8*G/n^2))
    ∃ P Q R : U, Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 16384*(m:ℝ)*r*G^2 < n^10 → Pairs (strong A B C P Q R c d u) m := by
  intro c d u
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  let k := 8*G/n^2
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 2 ≤ d := by
    rw [show d = _ from rfl,le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have he : 3*u*k=(d-1)/2 := by
    change 3*((d-1)/(6*k))*k=_
    field_simp
    ring
  have h1 : γ ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  obtain ⟨P,Q,R,hp,hq,ht,h₁,h₂,h₃,hm⟩ := fixed_matching A B C hid hk.le hu hc h1
    (by rw [he]; linarith only [hd] : 1+3*u*k ≤ d)
  refine ⟨P,Q,R,hp,hq,ht,h₁,h₂,h₃,fun m h => hm m ?_⟩
  have h2 : d*r=n^3/16 := by unfold d; field_simp
  have h3 : c*γ ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg hc).trans_eq (by unfold c; field_simp)
  have h4 : 2*(m:ℝ)*k^2 < d/4*(n^3/2) := by
    unfold k d
    field_simp
    linarith only [h]
  exact h4.trans_le (mul_le_mul (by linarith only [hd,he]) (by linarith only [h2,h3])
    (by positivity) (by linarith only [hd,he]))

#print axioms budget
end
end GrowthFront
