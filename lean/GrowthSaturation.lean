import GrowthFilterFrame
import GrowthTripleLarge

/-! Classical multiplication on a selected set of first-leg coordinates,
and a constant scaling on the others. -/
namespace GrowthSaturation
open Matrix GrowthTriple GrowthExact GrowthFilter Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "R" => (ι × ι) × ι
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
local notation "M" => Matrix ι ι ℂ
variable (S : Finset (ι × ι)) (r : ℝ)

def first (t : R) : M := unit t.1
def second (t : R) : M := unit (t.1.2,t.2)
def weight (u : I) := if u ∈ S then (1:ℝ) else r
def third (t : R) : M := (weight S r t.1 : ℂ) • unit (t.2,t.1.1)

theorem value (hr : 0 ≤ r) (t : R) :
    growth (first t) (second t) (third S r t) = weight S r t.1 := by
  have hh : 0 ≤ weight S r t.1 := by unfold weight; split <;> positivity
  simp [growth,first,second,third,norm_smul,GrowthFilter.unit_norm,Real.norm_of_nonneg hh]

omit [Fintype ι] in
theorem entry (u v : I) : flat unit u v = if v = u then 1 else 0 := by
  simp [unit,flat]

theorem difference (a b c d e f : ι) :
    residual first second (third S r) ((a,b),(c,d),(e,f)) =
      if f=a ∧ e=d ∧ c=b then 1 - (weight S r (a,b) : ℂ) else 0 := by
  rw [GrowthTriple.residual,raw,sum_eq_single ((a,b),d)]
  · simp only [flat,first,second,third,unit,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Prod.mk.injEq,eq_self, and_true,ite_true,one_mul]
    by_cases h : c=b <;> by_cases k : e=d <;> by_cases j : f=a <;> simp [h,k,j]
  · rintro ⟨i,k⟩ _ h
    by_cases h1 : (a,b) = i
    · subst i
      have hk : d ≠ k := fun he => h (by rw [he])
      simp [flat,second,unit,hk]
    simp only [flat,first,unit,Matrix.of_apply]
    rw [ite_eq_right_iff.mpr (fun k => False.elim (h1 k)),zero_mul]
  · simp

theorem error_sum :
    ∑ p, ‖residual first second (third S r) p‖^2 =
      (n^2-S.card) * n * (1-r)^2 := by
  have h (u : I) : ∑ v : I, ∑ w : I,
      ‖residual first second (third S r) (u,v,w)‖^2 = n * (1-weight S r u)^2 := by
    rcases u with ⟨a,b⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,difference]
    rw [sum_eq_single b]
    · have he (d : ι) : (∑ e : ι, ∑ f : ι,
        ‖if f=a ∧ e=d ∧ True then 1-(weight S r (a,b) : ℂ) else (0:ℂ)‖^2)
          = (1-weight S r (a,b))^2 := by
        rw [sum_eq_single d]
        · rw [sum_eq_single a]
          · simp [← Complex.ofReal_one,← Complex.ofReal_sub]
          · intro f _ hf; simp [hf]
          · simp
        · intro e _ he; simp [he]
        · simp
      simp only [he,sum_const,card_univ,nsmul_eq_mul]
    · intro c _ hc; simp [hc]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=I) (α₂:=I),h]
  rw [← sum_add_sum_compl S]
  have h₀ : ∑ u ∈ S, n * (1 - weight S r u)^2 = 0 := by
    exact sum_eq_zero fun u hu => by simp [weight,hu]
  rw [h₀,zero_add,sum_congr rfl (g:=fun _ => n*(1-r)^2)
    (fun u hu => by simp [weight,mem_compl.mp hu]),sum_const,nsmul_eq_mul,card_compl,
    Nat.cast_sub (card_le_univ _),Fintype.card_prod,Nat.cast_mul]
  ring

#print axioms value
#print axioms difference
#print axioms error_sum

end
end GrowthSaturation
