import GrowthInternalSlice

/-! A matching at one first coordinate is charged against a Euclidean
profile. An arbitrary array of errors costs its Frobenius norm times the
square root of the number of selected entries. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {σ ι I J K U ρ A : Type} [Fintype σ] [Fintype ι] [Fintype A]
  [Fintype U] [Fintype I] [Fintype J] [Fintype K] [Fintype ρ]

omit [Fintype U] in
theorem inj_sq {𝕜 : Type} [RCLike 𝕜] (v : Row 𝕜 ι) (j : U → ι)
    (hj : Function.Injective j) (S : Finset U) :
    (∑ u ∈ S, ‖v () (j u)‖^2) ≤ ‖v‖^2 := by
  classical
  rw [GrowthAlignment.rowSquare,Fintype.sum_unique,← sum_image (f := fun a => ‖v () a‖^2) hj.injOn]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem matching (y z : Row ℂ ι) (j k : U → ι)
    (hj : Function.Injective j) (hk : Function.Injective k) :
    (∑ u, ‖y () (j u)‖ * ‖z () (k u)‖) ≤ ‖y‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (sum_mul_sq_le_sq_mul_sq univ (fun u => ‖y () (j u)‖) (fun u => ‖z () (k u)‖)).trans
  exact mul_le_mul (inj_sq y j hj _) (inj_sq z k hk _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private def perTerm (h : σ) (v : Out ℂ σ ι) : Row ℝ σ :=
  Matrix.of fun _ i => ‖v.x () i‖ * (‖retain h v.y‖ * ‖retain h v.z‖)

private theorem norm_perTerm (h : σ) (v : Out ℂ σ ι) :
    ‖perTerm h v‖ = mass (part h v) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold mass; positivity)).mp
  simp only [perTerm,part,mass,mul_pow, GrowthAlignment.rowSquare,Fintype.sum_unique,
    Matrix.of_apply,Real.norm_eq_abs,sq_abs,← sum_mul]

def signal (v : ρ → Out ℂ σ ι) (h : σ) : Row ℝ σ := ∑ t, perTerm h (v t)

theorem signal_cost (v : ρ → Out ℂ σ ι) : ∑ h, ‖signal v h‖ ≤ growth v := by
  calc
    _ ≤ ∑ h, ∑ t, mass (part h (v t)) := by
      refine sum_le_sum fun h _ => ?_
      simpa only [signal,norm_perTerm] using norm_sum_le univ (fun t => perTerm h (v t))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => sum_part (v t)

omit [Fintype σ] in
theorem signal_bound (v : ρ → Out ℂ σ ι) (h i : σ) (j k : U → ι)
    (hj : Function.Injective j) (hk : Function.Injective k) :
    (∑ u, ‖entry v h (i,j u,k u)‖) ≤ signal v h () i := by
  rw [signal,Matrix.sum_apply]
  calc
    _ ≤ ∑ u, ∑ t, ‖(v t).x () i‖ *
        (‖retain h (v t).y () (j u)‖ * ‖retain h (v t).z () (k u)‖) := by
      refine sum_le_sum fun u _ => ?_
      simpa only [entry,value_apply,retain,Matrix.of_apply,norm_mul] using
        norm_sum_le univ (fun t => (v t).x () i *
          ((v t).y () (h,j u) * (v t).z () (h,k u)))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (matching _ _ j k hj hk) (norm_nonneg _)

/-- The residual block at a given sector, restricted to the specified
internal coordinates. Rows correspond to the tentative label. -/
abbrev Error (σ ι A : Type) := σ → Matrix σ (ι × ι × A) ℂ

def errRow (E : Error σ ι A) (h i : σ) : Row ℂ (ι × ι × A) :=
  Matrix.of fun _ p => E h i p

def factor (U A : Type) [Fintype U] [Fintype A] : ℝ :=
  Real.sqrt ((Fintype.card U : ℝ) * Fintype.card A)

def noise (U : Type) [Fintype U] (E : Error σ ι A) (h : σ) : Row ℝ σ :=
  Matrix.of fun _ i => factor U A * ‖errRow E h i‖

theorem noise_cost (E : Error σ ι A) (h : σ) : ‖noise U E h‖ = factor U A * ‖E h‖ := by
  have hf : 0 ≤ factor U A := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [noise,errRow,mul_pow,GrowthAlignment.rowSquare,Fintype.sum_unique,
    Matrix.of_apply,Real.norm_eq_abs,sq_abs,← mul_sum]

omit [Fintype σ] in
theorem noise_bound (E : Error σ ι A) (h i : σ) (j k : U → ι)
    (hj : Function.Injective j) :
    (∑ u, ∑ a, ‖E h i (j u,k u,a)‖) ≤ noise U E h () i := by
  let f := fun p : U × A => (j p.1,k p.1,p.2)
  have hi : Function.Injective f := by
    rintro ⟨u,a⟩ ⟨u',a'⟩ he
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (hj he.1) he.2.2
  have hf : 0 ≤ factor U A := Real.sqrt_nonneg _
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : U × A => (1:ℝ))
    (fun p => ‖errRow E h i () (f p)‖)
  have he := hs.trans (mul_le_mul_of_nonneg_left (inj_sq _ _ hi univ)
    (sum_nonneg fun _ _ => sq_nonneg _))
  change _ ≤ factor U A * ‖errRow E h i‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,factor,Real.sq_sqrt (by positivity)]
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,f,errRow,Matrix.of_apply] using he

def profile (U : Type) [Fintype U] (v : ρ → AtomMM σ ι I J K) (E : Error σ ι (I × J × K))
    (h : σ) : Row ℝ σ := signal (compress ∘ v) h + noise U E h

theorem profile_cost (U : Type) [Fintype U] (v : ρ → AtomMM σ ι I J K)
    (E : Error σ ι (I × J × K)) :
    ∑ h, ‖profile U v E h‖ ≤ growth v + factor U (I × J × K) * ∑ h, ‖E h‖ := by
  have hs := signal_cost (compress ∘ v)
  rw [cost] at hs
  calc
    _ ≤ ∑ h, (‖signal (compress ∘ v) h‖ + ‖noise U E h‖) :=
      sum_le_sum fun _ _ => norm_add_le _ _
    _ ≤ _ := by
      simp only [sum_add_distrib,noise_cost,← mul_sum]
      exact add_le_add_left hs _

omit [Fintype σ] in
/-- Componentwise errors may have arbitrary phase. No off-support or
unmatched entry equation is required. -/
theorem profile_bound (v : ρ → AtomMM σ ι I J K) (E : Error σ ι (I × J × K))
    (h i : σ) (j k : U → ι) (hj : Function.Injective j) (hk : Function.Injective k)
    (m : ℝ) (he : ∀ u a, m ≤ ‖cyclic v h (i,j u,k u) a‖ + ‖E h i (j u,k u,a)‖) :
    (Fintype.card U : ℝ) * (Fintype.card (I × J × K) * m) ≤ profile U v E h () i := by
  have hh (u) : (Fintype.card (I × J × K) : ℝ) * m ≤
      ‖entry (compress ∘ v) h (i,j u,k u)‖ + ∑ a, ‖E h i (j u,k u,a)‖ := by
    have hu := sum_le_sum (s := univ) (fun a _ => he u a)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add_left (dominate v h _) _)
  have hh' := sum_le_sum (s := univ) (fun u _ => hh u)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh'
  exact hh'.trans (add_le_add (signal_bound _ _ _ _ _ hj hk) (noise_bound _ _ _ _ _ hj))

#print axioms profile_bound
#print axioms profile_cost
end
end GrowthInternal
