import GrowthTripleRobust

/-! Any fractional cover of a proposed list of products certifies a
lower bound on its relative Frobenius coefficient error. -/
namespace GrowthTriple
open Matrix GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem obstruction [DecidableEq τ] {κ : Type} [Fintype κ]
    (hn : 0 < n) (S : κ → Finset τ) (w : κ → ℝ) (v : τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ t, 0 ≤ v t)
    (hcover : ∀ t, 1 ≤ v t + ∑ i, if t ∈ S i then w i else 0) :
    1 - ((∑ t, v t * (g t / n^3)) +
      ∑ i, w i * (min (dim (flat A) (S i))
        (min (dim (flat B) (S i)) (dim (flat C) (S i))) / n^2)) ≤
      Real.sqrt ((∑ p, ‖residual A B C p‖^2) / n^3) := by
  let ε := Real.sqrt ((∑ p, ‖residual A B C p‖^2) / n^3)
  have he : (∑ p, ‖residual A B C p‖^2) ≤ n^3 * ε^2 := by
    unfold ε
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,hp,_,ht,hs⟩ := robust A B C hn (Real.sqrt_nonneg _) he
  rw [sub_le_comm]
  apply hp.trans
  calc
    _ ≤ ∑ t, (v t + ∑ i, if t ∈ S i then w i else 0) * p t :=
      sum_le_sum fun t _ => le_mul_of_one_le_left (ht t).1 (hcover t)
    _ = (∑ t, v t * p t) + ∑ i, w i * ∑ t ∈ S i, p t := by
      simp_rw [add_mul,sum_mul,ite_mul,zero_mul]
      rw [sum_add_distrib,sum_comm (s := univ) (t := univ)]
      simp_rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (by positivity : 0 < n^3)).mpr (by rw [mul_comm]; exact (ht t).2)) (hv t)
      · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (by positivity : 0 < n^2)).mpr ?_) (hw i)
        rw [mul_comm]
        exact le_min (hs (S i)).1 (le_min (hs (S i)).2.1 (hs (S i)).2.2)

#print axioms obstruction
end
end GrowthTriple
