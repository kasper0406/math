import GrowthRouteBlock
import GrowthSpreadNextRank

/-! Ordered tests also detect arbitrary complex-weighted low-rank kernels. -/
namespace GrowthRoute
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α C σ ι ρ H U : Type} [Fintype α] [Fintype C]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype H] [Fintype U]
  {tag : C → α → Finset α}

def Directed (tag : C → α → Finset α) : Prop :=
  ∀ x y, x ≠ y → ∃ c, y ∈ tag c x

theorem directed_cover (hc : Directed tag) (M : Matrix α α ℂ) (m : ℝ)
    (hd : ∀ x, M x x = m) :
    ‖M‖^2 ≤ (Fintype.card α : ℝ) * m^2 + ∑ c, observed M tag c := by
  classical
  let e (x y : α) := ‖M x y‖^2
  let obs (x y : α) := ∑ c, if y ∈ tag c x then e x y else 0
  have hs : ∑ x, ∑ y, obs x y = ∑ c, observed M tag c := by
    simp only [obs,observed,e]
    rw [sum_comm (γ := C)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [GrowthAlignment.rowSquare]
  calc
    _ ≤ ∑ x, ∑ y, ((if x = y then m^2 else 0) + obs x y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · subst y
        simp only [ite_true,hd,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        exact le_add_of_nonneg_right (sum_nonneg fun c _ => by split <;> simp [e])
      simp only [h, ↓reduceIte,zero_add]
      obtain ⟨c,hc'⟩ := hc x y h
      unfold obs
      simpa only [hc', ↓reduceIte,e] using single_le_sum
        (f := fun d => if y ∈ tag d x then e x y else 0)
        (fun _ _ => by split <;> simp [e]) (mem_univ c)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [hs]
      simp

private theorem combine (A D Q K b m S G : ℝ)
    (ha : 0 ≤ A) (hd : 0 < D) (hk : 0 ≤ K) (hk' : 2*K ≤ D)
    (he : (D*b)^2 ≤ K*m) (hc : m ≤ D*b^2 + S)
    (ht : A*S ≤ Q*(D*G^2)) : A*D*b^2 ≤ 2*Q*K*G^2 := by
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = 2*A*(D*b)^2 - A*D^2*b^2 := by ring
    _ ≤ 2*A*(K*m) - A*D*(2*K)*b^2 := by
      apply sub_le_sub (mul_le_mul_of_nonneg_left he (by positivity))
      rw [show A*D^2 = A*D*D by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity)) (sq_nonneg _)
    _ = 2*A*K*m - 2*A*K*(D*b^2) := by ring
    _ ≤ 2*A*K*(D*b^2 + S) - 2*A*K*(D*b^2) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl
    _ = 2*K*(A*S) := by ring
    _ ≤ 2*K*(Q*(D*G^2)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- Only the rank and common diagonal of the detected matrix matter.
It need not be Hermitian. -/
theorem rank_batch [Nonempty α] (P : Probe tag H U σ ι) (hc : Directed tag)
    (K : ℝ) (hk : 0 ≤ K) (hk' : 2*K ≤ Fintype.card α)
    (m : ℝ) (hm : 0 ≤ m) (M : Matrix α α ℂ) (hr : M.rank ≤ K)
    (hd : ∀ x, M x x = m) (v : ρ → Out ℂ σ ι) (ht : Sees P M v 1) :
    ((Fintype.card H : ℝ)^2 * Fintype.card U * Fintype.card α) * m^2 ≤
      2 * (Fintype.card C : ℝ) * K * (growth v)^2 := by
  classical
  have htr : (Fintype.card α : ℝ) * m ≤ RCLike.re M.trace := by
    simp [Matrix.trace,hd]
  have he := (GrowthSpreadNext.trace_rank M (by positivity) htr).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  refine combine _ _ _ _ _ _ _ _ (by positivity) (by positivity) hk hk' he
    (directed_cover hc M m hd) ?_
  simpa only [one_pow,mul_one,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using
    sum_le_sum (s := univ) (fun c _ => label_observed P M v 1 ht c)
#print axioms rank_batch
end
end GrowthRoute
