import GrowthFusionMaps
import GrowthInternalSlice

/-! No internal rank or dimension loss in the shared-leg bound.
The output factors may entangle dot and matrix coordinates arbitrarily. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthRoute
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H D I J K ρ A : Type} [RCLike 𝕜] [Fintype H] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype ρ] [Fintype A]

abbrev Full (𝕜 H D I J K : Type) :=
  Atom 𝕜 (H × I × J) ((H × D) × J × K) ((H × D) × K × I)

def cut (x : Row 𝕜 (H × I × J)) (i : I) (j : J) : Row 𝕜 H :=
  Matrix.of fun _ h => x () (h,i,j)

def normTable (x : Row 𝕜 (H × I × J)) : Matrix I J ℝ :=
  Matrix.of fun i j => ‖cut x i j‖

theorem normTable_norm (x : Row 𝕜 (H × I × J)) : ‖normTable x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [GrowthAlignment.rowSquare,normTable,Matrix.of_apply,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),cut,Fintype.sum_unique,Fintype.sum_prod_type]
  rw [sum_comm (f := fun h (i : I) => ∑ j : J, ‖x () (h,i,j)‖^2)]
  exact sum_congr rfl fun _ _ => sum_comm

def fiber (p : I × J × K) (u : Full 𝕜 H D I J K) : Out 𝕜 H D :=
  ⟨cut u.x p.1 p.2.1,cut u.y p.2.1 p.2.2,cut u.z p.2.2 p.1⟩

theorem fibers (v : ρ → Full 𝕜 H D I J K) :
    ∑ p, growth (fiber p ∘ v) ≤ growth v := by
  unfold growth
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  have h := GrowthInternal.triangle (normTable (v t).x) (normTable (v t).y) (normTable (v t).z)
  rw [normTable_norm,normTable_norm,normTable_norm] at h
  exact h

theorem internal [DecidableEq D] (v : A → ρ → Full 𝕜 H D I J K)
    (k : A → ℕ)
    (hs : ∀ p a, (shared (fiber p ∘ v a)).rank ≤ k a)
    (hr : ∀ p a h, (matched (fiber p ∘ v a) h).rank ≤ k a)
    (hid : ∀ p h, ∑ a, matched (fiber p ∘ v a) h = 1) :
    (Fintype.card (I × J × K) : ℝ)^2 * ((Fintype.card H : ℝ) * Fintype.card D)^3 ≤
      (∑ a, growth (v a))^2 * ∑ a, (k a : ℝ)^2 := by
  let V := (Fintype.card (I × J × K) : ℝ)
  let C := ((Fintype.card H : ℝ) * Fintype.card D)^3
  let R := ∑ a, (k a : ℝ)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hr0 : 0 ≤ R := by unfold R; positivity
  have h (p : I × J × K) : Real.sqrt C ≤
      (∑ a, growth (fiber p ∘ v a)) * Real.sqrt R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by unfold growth mass; positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hr0]
    exact sizes _ k (hs p) (hr p) (hid p)
  have he : V * Real.sqrt C ≤ (∑ a, growth (v a)) * Real.sqrt R := by
    have hu := sum_le_sum (s := univ) (fun p _ => h p)
    rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (sum_le_sum fun a _ => fibers (v a)) (Real.sqrt_nonneg R))
  have hh := pow_le_pow_left₀ (by unfold V; positivity) he 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hr0] at hh
  exact hh

theorem internal_maps [DecidableEq D] (β : A → Type) [∀ a, Fintype (β a)]
    (v : A → ρ → Full 𝕜 H D I J K)
    (hv : ∀ p a, Routed (β a) (fiber p ∘ v a))
    (hid : ∀ p h, ∑ a, matched (fiber p ∘ v a) h = 1) :
    (Fintype.card (I × J × K) : ℝ)^2 * ((Fintype.card H : ℝ) * Fintype.card D)^3 ≤
      (∑ a, growth (v a))^2 * ∑ a, (Fintype.card (β a) : ℝ)^2 :=
  internal v (fun a => Fintype.card (β a)) (fun p a => (hv p a).ranks.1)
    (fun p a => (hv p a).ranks.2) hid

#print axioms fibers
#print axioms internal
#print axioms internal_maps
end
end GrowthFusion
