import GrowthFusionFrame

/-! Any exact representation of a Fourier subproblem must pay
for its squared Frobenius mass, even after changing every factor. -/
namespace GrowthFusion
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 G I J K ρ : Type} [RCLike 𝕜] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype ρ] {χ : G → G → 𝕜}

def wave (χ : G → G → 𝕜) (g : G → 𝕜) (x : G) := ∑ r, χ r x * g r

def Realizes (χ : G → G → 𝕜) (σ : I → J → K → G)
    (g : G → 𝕜) (u : ρ → Atom 𝕜 I J K) : Prop :=
  ∀ i j k, value u ((),(),()) (i,j,k) = wave χ g (σ i j k)

def energy (σ : I → J → K → G) (f : G → 𝕜) := ∑ i, ∑ j, ∑ k, ‖f (σ i j k)‖^2

omit [DecidableEq G] in
theorem pairing (X : I → G) (Y : J → G) (Z : K → G) (σ : I → J → K → G)
    (hs : ∀ r i j k, χ r (σ i j k) = χ r (X i) * (χ r (Y j) * χ r (Z k)))
    (g : G → 𝕜) (u : ρ → Atom 𝕜 I J K) (hu : Realizes χ σ g u) :
    (energy σ (wave χ g) : 𝕜) = ∑ t, ∑ r, g r * against χ X Y Z (u t) r := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ t, ∑ r, χ r (σ i j k) * g r *
        (starRingEnd 𝕜) ((u t).x () i * ((u t).y () j * (u t).z () k)) := by
      simp only [energy,RCLike.ofReal_sum,RCLike.ofReal_pow,← RCLike.mul_conj]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [← sum_mul,← mul_sum,← map_sum,← value_apply,hu i j k,wave]
    _ = ∑ p : I × J × K, ∑ q : ρ × G, χ q.2 (σ p.1 p.2.1 p.2.2) * g q.2 *
        (starRingEnd 𝕜) ((u q.1).x () p.1 * ((u q.1).y () p.2.1 * (u q.1).z () p.2.2)) := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
      simp only [against,eval,sum_mul]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [hs,map_mul,map_mul]
      ring

theorem Frame.upper (hc : Frame χ) (X : I → G) (Y : J → G) (Z : K → G)
    (hx : Function.Injective X) (hy : Function.Injective Y) (σ : I → J → K → G)
    (hs : ∀ r i j k, χ r (σ i j k) = χ r (X i) * (χ r (Y j) * χ r (Z k)))
    (g : G → 𝕜) (u : ρ → Atom 𝕜 I J K) (hu : Realizes χ σ g u)
    (b : ℝ) (hb : 0 ≤ b) (hg : ∀ r, ‖g r‖ ≤ b) :
    energy σ (wave χ g) ≤ b * ((Fintype.card G : ℝ) * Real.sqrt (Fintype.card K)) * growth u := by
  have he : 0 ≤ energy σ (wave χ g) := by unfold energy; positivity
  calc
    _ = ‖(energy σ (wave χ g) : 𝕜)‖ := by rw [RCLike.norm_ofReal,abs_of_nonneg he]
    _ ≤ _ := by
      rw [pairing X Y Z σ hs g u hu,growth,mul_sum]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun t _ => ?_
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (hc.dual X Y Z hx hy (u t)) hb)
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun r _ => by rw [norm_mul]; gcongr; exact hg r

#print axioms Frame.upper
end
end GrowthFusion
