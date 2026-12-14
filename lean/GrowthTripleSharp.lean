import GrowthTripleQuadratic

/-! Optimize the product multiplier for each fractional cover. -/
namespace GrowthTriple
open Matrix GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem optimize (a v e : ℝ) (hv : 0 ≤ v) (he : 0 ≤ e)
    (test : ∀ c, 1 < c → a - c*v ≤ rate c * e) :
    (max (a-v) 0)^2 ≤ max a 0 * e := by
  rcases le_or_gt a v with hav|hav
  · rw [max_eq_right (sub_nonpos.mpr hav),zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (le_max_right _ _) he
  have ha := hv.trans_lt hav
  have hap : 0 < a+v := by positivity
  have ham := sub_pos.mpr hav
  rw [max_eq_left ham.le,max_eq_left ha.le]
  let c := 2*a/(a+v)
  have hc : 1 < c := (lt_div_iff₀ hap).mpr (by linarith)
  have hc' : c-1 = (a-v)/(a+v) := by unfold c; field_simp; ring
  have hr : rate c = a^2/((a+v)*(a-v)) := by
    rw [rate,hc']
    unfold c
    field_simp
    ring
  have h := test c hc
  rw [hr] at h
  unfold c at h
  field_simp at h
  linarith only [h]

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem sharp_cover [DecidableEq τ] {κ : Type} [Fintype κ]
    (hn : 0 < n) (S : κ → Finset τ) (w : κ → ℝ) (v : τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ t, 0 ≤ v t)
    (hcover : ∀ t, 1 ≤ v t + ∑ i, if t ∈ S i then w i else 0) :
    let V := ∑ t, v t * (g t / n^3)
    let W := ∑ i, w i * (min (dim (flat A) (S i))
      (min (dim (flat B) (S i)) (dim (flat C) (S i))) / n^2)
    (max (1-W-V) 0)^2 ≤ max (1-W) 0 * ((∑ p, ‖residual A B C p‖^2) / n^3) := by
  intro V W
  have hv' : 0 ≤ V := sum_nonneg fun t _ => mul_nonneg (hv t) (by unfold growth; positivity)
  apply optimize _ _ _ hv' (by positivity)
  intro c hc
  let ε := Real.sqrt ((∑ p, ‖residual A B C p‖^2) / n^3)
  have hε : ε^2 = (∑ p, ‖residual A B C p‖^2) / n^3 := Real.sq_sqrt (by positivity)
  have he : (∑ p, ‖residual A B C p‖^2) ≤ n^3 * ε^2 := by
    rw [hε,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,hp,_,ht,hs⟩ := tuned A B C hn hc he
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

#print axioms optimize
#print axioms sharp_cover
end
end GrowthTriple
