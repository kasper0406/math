import GrowthTripleSharp
import GrowthTransferTuned

/-! The optimized fractional-cover obstruction over either scalar field. -/
namespace GrowthTransfer
open Finset Matrix GrowthFraction GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTriple

variable (A B C : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem joint_cover [DecidableEq τ] {κ : Type} [Fintype κ]
    (hn : 0 < n) (S : κ → Finset τ) (w : κ → ℝ) (v : τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ t, 0 ≤ v t)
    (hcover : ∀ t, 1 ≤ v t + ∑ i, if t ∈ S i then w i else 0) :
    let V := ∑ t, v t * (g t / n^3)
    let W := ∑ i, w i * (min (dim (flat A) (S i))
      (min (dim (flat B) (S i)) (dim (flat C) (S i))) / n^2)
    (max (1-W-V) 0)^2 ≤ max (1-W) 0 * ((∑ p, ‖error A B C p‖^2) / n^3) := by
  intro V W
  have hv' : 0 ≤ V := sum_nonneg fun t _ => mul_nonneg (hv t) (by unfold growth; positivity)
  apply optimize _ _ _ hv' (by positivity)
  intro c hc
  let ε := Real.sqrt ((∑ p, ‖error A B C p‖^2) / n^3)
  have hε : ε^2 = (∑ p, ‖error A B C p‖^2) / n^3 := Real.sq_sqrt (by positivity)
  have he : (∑ p, ‖error A B C p‖^2) ≤ n^3 * ε^2 := by
    rw [hε,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,hp,_,ht,hs⟩ := tuned_bound A B C hn hc he
  rw [← hε]
  suffices hh : (∑ t, p t) ≤ c*V + W by linarith only [hp,hh]
  unfold V W
  rw [mul_sum]
  calc
    _ ≤ ∑ t, (v t + ∑ i, if t ∈ S i then w i else 0) * p t :=
      sum_le_sum fun t _ => le_mul_of_one_le_left (ht t).1 (hcover t)
    _ = (∑ t, v t * p t) + ∑ i, w i * ∑ t ∈ S i, p t := by
      simp_rw [add_mul,sum_mul,ite_mul,zero_mul]
      rw [sum_add_distrib,sum_comm (s := univ) (t := univ)]
      simp_rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · apply sum_le_sum
        intro t _
        rw [mul_left_comm c,← mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (by positivity : 0 < n^3)).mpr (by rw [mul_comm]; exact (ht t).2)) (hv t)
      · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (by positivity : 0 < n^2)).mpr ?_) (hw i)
        rw [mul_comm]
        exact le_min (hs (S i)).1 (le_min (hs (S i)).2.1 (hs (S i)).2.2)

#print axioms joint_cover

end
end GrowthTransfer
