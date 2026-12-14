import GrowthInternalPhase

/-! The elementary cost scale and a direct bound for batches that
use few active main phase classes. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open GrowthRoute.Mixed (Phase main)
open GrowthRoute.Digits (radix)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {σ ι τ β ρ I J K : Type} [Fintype σ] [Fintype ι] [Fintype τ] [Fintype β]
  [Fintype ρ] [Fintype I] [Fintype J] [Fintype K]

/-- Every formula for the final separated tensor has at least the
elementary growth. Only the diagonal cyclic coordinates are needed. -/
theorem baseline (v : ρ → AtomMM σ ι I J K)
    (hv : ∀ h j a, ‖cyclic v h (h,j,j) a‖ = 1) :
    (Fintype.card σ : ℝ) * (Fintype.card ι * volume I J K) ≤ growth v := by
  classical
  have he (h) (j) : volume I J K ≤ ‖entry (compress ∘ v) h (h,j,j)‖ := by
    simpa [hv,volume] using dominate v h (h,j,j)
  have hc (h) : (Fintype.card ι : ℝ) * volume I J K ≤ ‖signal (compress ∘ v) h‖ := by
    have hh := sum_le_sum (s := univ) (fun j _ => he h j)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    have hs := signal_bound (compress ∘ v) h h id id Function.injective_id Function.injective_id
    refine (hh.trans hs).trans ?_
    have hn := inj_sq (signal (compress ∘ v) h) id Function.injective_id {h}
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa using hn
  have ht := sum_le_sum (s := univ) (fun h _ => hc h)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact ht.trans ((signal_cost (compress ∘ v)).trans_eq (cost v))

variable {q d b : ℕ} [NeZero d] [NeZero b]

/-- Total number of active classes, counted separately for each batch. -/
def total (z : β → τ → Phase q) (g : β → τ → ℂ) : ℝ :=
  ∑ i, ((active (z i) (g i)).card : ℝ)

theorem total_le (z : β → τ → Phase q) (g : β → τ → ℂ) :
    total z g ≤ (Fintype.card β : ℝ) * Fintype.card τ := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    (show ((active (z i) (g i)).card : ℝ) ≤ Fintype.card τ from Nat.cast_le.mpr (active_card _ _)))
  simpa only [total,sum_const,card_univ,nsmul_eq_mul] using h

/-- All batches using at most N nonzero relative frequency classes. -/
def low (z : β → τ → Phase q) (g : β → τ → ℂ) (N : ℕ) : Finset β :=
  univ.filter fun i => (active (z i) (g i)).card ≤ N

/-- Except on the global growth and error budgets, other batches have
no influence on this bound on low-class weight. -/
theorem active_concentration (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b I J K)
    (N : ℕ) (M T L e : ℝ) (hv : 0 < volume I J K) (hm : M = (4*(b:ℝ))^(q+5))
    (ht : M ≤ T*(d:ℝ)^q)
    (hg : (∑ i, growth (w i)) ≤ L*(volume I J K*M^2))
    (he : errSq z s g w univ ≤ e^2*(volume I J K*M^2)) :
    M * (weight g (low z g N))^2 ≤
      2 * ((q:ℝ)+1) * T^4 * (T*N*L^2 + total z g*e^2) := by
  let S := low z g N
  have hr (i) (hi : i ∈ S) : rankAt d z g i ≤ (N:ℝ) :=
    (rankAt_active z hz g i).trans (Nat.cast_le.mpr (mem_filter.mp hi).2)
  have hg' : (∑ i ∈ S, growth (w i)) ≤ ∑ i, growth (w i) :=
    sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => by unfold mass; positivity
  have he' : errSq z s g w S ≤ errSq z s g w univ :=
    sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ i ∈ S, rankAt d z g i) ≤ total z g := by
    apply (sum_le_sum (s := S) (fun i _ => rankAt_active (d:=d) z hz g i)).trans
    exact sum_le_univ_sum_of_nonneg fun _ => by positivity
  apply (concentration hb z hz s g w S M T N L e hv hm ht (by positivity)
    hr (hg'.trans hg) (he'.trans he)).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) _) (by positivity)


section Elementary
open GrowthGadget
variable [DecidableEq σ] [DecidableEq ι] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The elementary expansion of the final separated tensor. -/
def elementary (a : σ × ι × I × J × K) : AtomMM σ ι I J K :=
  ⟨basis (a.1,a.2.2.1,a.2.2.2.1), basis ((a.1,a.2.1),a.2.2.2.1,a.2.2.2.2),
    basis ((a.1,a.2.1),a.2.2.2.2,a.2.2.1)⟩

theorem elementary_cost :
    growth (elementary (σ:=σ) (ι:=ι) (I:=I) (J:=J) (K:=K)) =
      (Fintype.card σ : ℝ) * (Fintype.card ι * volume I J K) := by
  simp [growth,mass,elementary,basis_unit,volume,Fintype.card_prod]

/-- Full output equality, including coordinates away from the support. -/
theorem elementary_value (g h l : σ) (i j : ι) (p p' : I) (u u' : J) (v v' : K) :
    value elementary ((),(),()) ((g,p,u),((h,i),u',v),((l,j),v',p')) =
      if g = h ∧ h = l ∧ i = j ∧ p = p' ∧ u = u' ∧ v = v' then 1 else 0 := by
  rw [value_apply,sum_eq_single (g,i,p,u,v)]
  · simp only [elementary,basis,Matrix.of_apply,Prod.mk.injEq,eq_self,ite_true,one_mul]
    split_ifs <;> simp_all
  · rintro ⟨a,b,c,e,f⟩ _ hn
    simp only [elementary,basis,Matrix.of_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  · simp

theorem optimal (v : ρ → AtomMM σ ι I J K) (he : value v = value elementary) :
    growth (elementary (σ:=σ) (ι:=ι) (I:=I) (J:=J) (K:=K)) ≤ growth v := by
  rw [elementary_cost]
  apply baseline
  rintro h i ⟨p,u,a⟩
  simp [cyclic,he,elementary_value]
end Elementary

#print axioms baseline
#print axioms optimal
#print axioms active_concentration
end
end GrowthInternal
