import GrowthFilterShrink

/-! Charges for approximately low-dimensional sublists, measured by relative
squared distance in an arbitrary orthonormal basis. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (X : Matrix (ι × ι) (ι × ι) ℂ) (hX : Orth X) (J : Finset (ι × ι)) (s : ℝ)

variable (A : τ → Matrix ι ι ℂ)

def Leg (f : τ → ℝ) : Prop :=
  ∃ L : U, ‖L.det‖ = 1 ∧ ∀ t, ‖L * column (flat A t)‖ ≤ ‖A t‖ * exp (-f t)

theorem idle : Leg A (fun _ => 0) := by
  refine ⟨1,by simp,fun t => ?_⟩
  simp only [col_norm,one_mulVec,flat,Fintype.sum_prod_type,
    ← GrowthAlignment.rowSquare,Real.sqrt_sq (norm_nonneg _),neg_zero,exp_zero,mul_one,le_refl]

include hX in
theorem leg (hn : 0 < n) (b : τ → ℝ)
    (hb : ∀ t, (1 - exp (-s)^2) * outside X J (flat A t) ≤
      (exp (-b t)^2 - exp (-s)^2) * ‖A t‖^2) :
    Leg A (fun t => b t - offset J s) := by
  refine ⟨shrink X J s,volume X hX J s hn,fun t => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have he : (∑ i, ‖(X *ᵥ flat A t) i‖^2) = ‖A t‖^2 := energy X hX (A t)
  rw [response,he,neg_sub,sub_eq_add_neg (offset J s),Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb t)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

variable [DecidableEq τ]

include hX in
theorem near (hn : 0 < n) (hs : 0 ≤ s) (S : Finset τ) (b : ℝ)
    (hb : ∀ t ∈ S, (1 - exp (-s)^2) * outside X J (flat A t) ≤
      (exp (-b)^2 - exp (-s)^2) * ‖A t‖^2) :
    Leg A (fun t => (if t ∈ S then b else 0) - offset J s) := by
  refine leg X hX J s A hn (fun t => if t ∈ S then b else 0) fun t => ?_
  by_cases h : t ∈ S
  · rw [ite_eq_left_iff.mpr (fun k => False.elim (k h))]; exact hb t h
  rw [ite_eq_right_iff.mpr (fun k => False.elim (h k)),neg_zero,exp_zero,one_pow]
  have he : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [exp_pos (-s)])
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq
    (energy X hX (A t))

omit [DecidableEq τ] in
theorem combine (B C : τ → Matrix ι ι ℂ)
    {f g h : τ → ℝ} (ha : Leg A f) (hb : Leg B g) (hc : Leg C h) :
    Test A B C (fun t => f t + g t + h t) := by
  obtain ⟨L,hL,hl⟩ := ha
  obtain ⟨M,hM,hm⟩ := hb
  obtain ⟨N,hN,hn⟩ := hc
  refine ⟨L,M,N,hL,hM,hN,fun t => ?_⟩
  simp only [cost,growth,neg_add,Real.exp_add]
  exact (mul_le_mul (mul_le_mul (hl t) (hm t) (by positivity) (by positivity))
    (hn t) (by positivity) (by positivity)).trans_eq (by ring)

#print axioms leg
#print axioms near
#print axioms combine

end
end GrowthFilter
