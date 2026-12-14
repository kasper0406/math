import GrowthSignal

/-! A common first coefficient after arbitrary outer matrix substitution.
Neither the original labels nor their separation are needed. -/
namespace GrowthSignal
open Matrix GrowthAlignment GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I U V L T : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype V] [Fintype L] [Fintype T]
local notation "n" => (Fintype.card I:ℝ)
local notation "m" => (Fintype.card L:ℝ)

variable (X : U → Matrix I I 𝕜) (Y Z : V → Matrix I I 𝕜)
  (f g : U → V → L → 𝕜)

def full (Y : V → Matrix I I 𝕜) (f : U → V → L → 𝕜)
    (u : U) (v : V) : Matrix (L × I) I 𝕜 :=
  of fun p j => f u v p.1 * Y v p.2 j

def literal := ∑ u, ∑ v, ‖X u‖ * ‖full Y f u v‖ * ‖full Z g u v‖

def costs (t : L) (u : U) (v : V) :=
  ‖f u v t * g u v t‖ * growth (X u) (Y v) (Z v)

omit [Fintype U] [Fintype V] in
theorem full_norm (u : U) (v : V) :
    ‖full Y f u v‖^2 = (∑ t, ‖f u v t‖^2) * ‖Y v‖^2 := by
  simp only [rowSquare,full,Fintype.sum_prod_type,of_apply,norm_mul,mul_pow,
    ← Finset.mul_sum,← Finset.sum_mul]

theorem paid : ∑ t, total (costs X Y Z f g t) ≤ literal X Y Z f g := by
  unfold total row literal
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  simp only [costs,growth,norm_mul,← Finset.sum_mul]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun t => ‖f u v t‖) (fun t => ‖g u v t‖)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow _ ‖full Z g u v‖,mul_pow _ ‖full Y f u v‖,
    full_norm Y f,full_norm Z g]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (‖X u‖*‖Y v‖*‖Z v‖)^2)).trans_eq
    (by ring)

omit [Fintype U] [Fintype L] in
theorem types_rank (t : L) (a : U → T → ℝ) (b : V → ℝ) (tag : V → T)
    (h : ∀ u v, ‖f u v t*g u v t‖ = a u (tag v)*b v) :
    (of (costs X Y Z f g t) : Matrix U V ℝ).rank ≤ Fintype.card T := by
  classical
  let A : Matrix U T ℝ := of fun u c => ‖X u‖ * a u c
  let B : Matrix T V ℝ := of fun c v => if c=tag v then b v*‖Y v‖*‖Z v‖ else 0
  have he : of (costs X Y Z f g t) = A * B := by
    ext u v
    simp [Matrix.mul_apply,A,B,costs,h,growth,mul_ite]
    ring
  rw [he]
  exact (rank_mul_le_left A B).trans (rank_le_card_width A)

/-- A bound for the actual expanded terms with two extra dot coordinates.
Only the matched diagonal slices must give the multiplication tensor. -/
theorem shared (k : ℝ) (hk : 0 ≤ k)
    (hc : ∀ t, ((of (costs X Y Z f g t) : Matrix U V ℝ).rank:ℝ) ≤ k)
    (ht : ∀ t, resolves X Y Z (fun u v => f u v t * g u v t) 1) :
    m^2*n^8 ≤ (literal X Y Z f g)^2 * k := by
  have he (t : L) : n^4 ≤ total (costs X Y Z f g t) * Real.sqrt k := by
    have hu : 0 ≤ total (costs X Y Z f g t) := by
      unfold total row costs growth
      positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk]
    have hb := rank_bound X Y Z _ (costs X Y Z f g t) (fun _ _ => le_rfl) zero_le_one (ht t)
    exact le_trans (le_of_eq (by ring)) (hb.trans (mul_le_mul_of_nonneg_left (hc t) (sq_nonneg _)))
  have hh := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.sum_mul] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_right (paid X Y Z f g) (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hk] at hs
  exact le_trans (le_of_eq (by ring)) hs

theorem types (a : U → T → ℝ) (b : V → ℝ) (tag : V → T)
    (h : ∀ t u v, ‖f u v t*g u v t‖ = a u (tag v)*b v)
    (ht : ∀ t, resolves X Y Z (fun u v => f u v t * g u v t) 1) :
    m^2*n^8 ≤ (literal X Y Z f g)^2 * Fintype.card T :=
  shared X Y Z f g _ (by positivity)
    (fun t => Nat.cast_le.mpr (types_rank X Y Z f g t a b tag (h t))) ht

#print axioms shared
#print axioms types
end
end GrowthSignal
