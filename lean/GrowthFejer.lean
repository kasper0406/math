import GrowthEigen

/-! A one-sided power-sum test using the Fejér kernel and its rotations.
The method is classical in the power-sum literature. -/
namespace GrowthEigen
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section

/-- An unnormalized Fejér sum evaluated on the closed unit disk. -/
def fejer (x : ℂ) (m : ℕ) : ℝ :=
  m + 2 * ∑ j ∈ range m, ∑ k ∈ range j, (x^(k+1)).re

theorem fejer_bound (x : ℂ) (hx : ‖x‖ ≤ 1) (m : ℕ) :
    ‖∑ j ∈ range m, x^j‖^2 ≤ fejer x m := by
  induction m with
  | zero => simp [fejer]
  | succ m ih =>
    let S := ∑ j ∈ range m, x^j
    have hu : (∑ j ∈ range (m+1), x^j) = 1 + x*S := by
      unfold S
      rw [sum_range_succ',pow_zero,mul_sum,add_comm]
      simp only [pow_succ']
    have hv : (x*S).re = ∑ k ∈ range m, (x^(k+1)).re := by
      simp only [S,mul_sum,pow_succ',← Complex.reCLM_apply,map_sum]
    have hw : ‖1 + x*S‖^2 = 1 + 2*(x*S).re + ‖x*S‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
      simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
      ring
    have hs : ‖x*S‖^2 ≤ fejer x m :=
      (pow_le_pow_left₀ (norm_nonneg _) (by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg S) hx : ‖x*S‖ ≤ ‖S‖) 2).trans ih
    rw [hu,hw,hv]
    unfold fejer at hs ⊢
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem fejer_nonneg (x : ℂ) (hx : ‖x‖ ≤ 1) (m : ℕ) : 0 ≤ fejer x m :=
  (sq_nonneg _).trans (fejer_bound x hx m)

def window (u x : ℂ) (m : ℕ) : ℝ :=
  fejer x m + (fejer (x*u) m + fejer (x*conj u) m)/2

theorem window_nonneg {u x : ℂ} (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1) (m : ℕ) :
    0 ≤ window u x m :=
  add_nonneg (fejer_nonneg _ hx _) (div_nonneg (add_nonneg
    (fejer_nonneg _ (by simpa only [norm_mul,hu,mul_one] using hx : ‖x*u‖ ≤ 1) _)
    (fejer_nonneg _ (by simpa only [norm_mul,Complex.norm_conj,hu,mul_one] using hx :
      ‖x*conj u‖ ≤ 1) _)) (by norm_num))

theorem window_diag {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) :
    (m : ℝ)^2/2 ≤ window u u m := by
  have he : u * conj u = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  have hs := fejer_bound 1 (by simp) m
  simp at hs
  unfold window
  rw [he]
  linarith only [hs,fejer_nonneg u hu.le m,fejer_nonneg (u*u) (by simp [hu]) m]

theorem window_eq (u x : ℂ) (m : ℕ) :
    window u x m = 2*m + 2 * ∑ j ∈ range m, ∑ k ∈ range j,
      (1+(u^(k+1)).re) * (x^(k+1)).re := by
  have h (k : ℕ) : (1+(u^(k+1)).re) * (x^(k+1)).re =
      (x^(k+1)).re + (((x*u)^(k+1)).re + ((x*conj u)^(k+1)).re)/2 := by
    rw [mul_pow,mul_pow,← map_pow,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [window,fejer,h,sum_add_distrib,← sum_div]
  ring

def moment (S : Multiset ℂ) (k : ℕ) : ℝ :=
  (S.map fun z => (z^(k+1)).re).sum

private theorem score_eq (S : Multiset ℂ) (u : ℂ) (m : ℕ) :
    (S.map fun x => window u x m).sum =
      2*m*S.card + 2 * ∑ j ∈ range m, ∑ k ∈ range j,
        (1+(u^(k+1)).re) * moment S k := by
  induction S using Multiset.induction_on with
  | empty => simp [moment]
  | @cons x S ih =>
    have hm (k : ℕ) : moment (x ::ₘ S) k = (x^(k+1)).re + moment S k := by simp [moment]
    rw [Multiset.map_cons,Multiset.sum_cons,ih,window_eq,Multiset.card_cons,Nat.cast_succ]
    simp only [hm,mul_add,sum_add_distrib]
    ring

private theorem dyadic (m : ℕ) : ∑ k ∈ range m, (1/2:ℝ)^(k+1) ≤ 1 := by
  have he : ∑ k ∈ range m, (1/2:ℝ)^(k+1) = 1 - (1/2:ℝ)^m := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

/-- Dimension-only one-sided power-sum test. In the normalized disk,
a point on the boundary forces a positive real moment by degree 12 n. -/
theorem boundary_moment {S : Multiset ℂ} {n : ℕ} (hn : S.card ≤ n)
    (hx : ∀ x ∈ S, ‖x‖ ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (hm : u ∈ S) :
    ∃ k < 12*n, n*(1/2:ℝ)^(k+1) < moment S k := by
  classical
  by_contra! h
  let m := 12*n+1
  have h₀ : (m:ℝ)^2/2 ≤ (S.map fun x => window u x m).sum := by
    rw [← Multiset.sum_map_erase hm]
    apply (window_diag hu m).trans
    apply le_add_of_nonneg_right
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨x,hx',rfl⟩ := Multiset.mem_map.mp hr
    exact window_nonneg hu (hx x (Multiset.mem_of_mem_erase hx')) m
  have h₁ (j : ℕ) (hj : j ∈ range m) :
      ∑ k ∈ range j, (1+(u^(k+1)).re) * moment S k ≤ 2*n := by
    calc
      _ ≤ ∑ k ∈ range j, 2*n*(1/2:ℝ)^(k+1) := by
        refine sum_le_sum fun k hk => ?_
        have hb := Complex.abs_re_le_norm (u^(k+1))
        rw [norm_pow,hu,one_pow] at hb
        obtain ⟨ha,hb⟩ := abs_le.mp hb
        rw [mul_assoc]
        have hj' := mem_range.mp hj
        have hk' := mem_range.mp hk
        exact (mul_le_mul_of_nonneg_left (h k (by unfold m at hj'; omega))
          (by linarith : 0 ≤ 1 + (u^(k+1)).re)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) (dyadic j)
  rw [score_eq] at h₀
  have h₂ := sum_le_sum h₁
  rw [sum_const,card_range,nsmul_eq_mul] at h₂
  have h₃ : (m : ℝ) * S.card ≤ (m : ℝ) * n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)
  have he : (m : ℝ) = 12*n+1 := by simp [m]
  rw [he] at h₀ h₂ h₃
  nlinarith only [h₀,h₂,h₃,Nat.cast_nonneg (α:=ℝ) n]

/-- If the real power sums through degree 12 n satisfy the indicated one-sided
upper bounds, then the whole multiset lies in the disk of radius 2 B. -/
theorem moment_radius {S : Multiset ℂ} {n : ℕ} (hn : S.card ≤ n)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k < 12*n, moment S k ≤ n*B^(k+1)) (z : ℂ) (hz : z ∈ S) :
    ‖z‖ ≤ 2*B := by
  classical
  by_contra! hz'
  obtain ⟨w, hw, hw'⟩ := exists_max_image S.toFinset (fun a => ‖a‖)
    ⟨z,Multiset.mem_toFinset.mpr hz⟩
  let r := ‖w‖
  have hr : 2*B < r := hz'.trans_le (hw' z (Multiset.mem_toFinset.mpr hz))
  have hr' : 0 < r := by linarith
  let T := S.map fun x => x / (r:ℂ)
  have he (x : ℂ) : ‖x/(r:ℂ)‖ = ‖x‖/r := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr']
  have ht : T.card ≤ n := by simpa [T] using hn
  have hx : ∀ x ∈ T, ‖x‖ ≤ 1 := by
    intro x h'
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp h'
    rw [he,div_le_one hr']
    exact hw' v (Multiset.mem_toFinset.mpr hv)
  have hu : ‖w/(r:ℂ)‖ = 1 := by rw [he]; exact div_self hr'.ne'
  obtain ⟨k,hk,hk'⟩ := boundary_moment ht hx hu
    (Multiset.mem_map.mpr ⟨w,Multiset.mem_toFinset.mp hw,rfl⟩)
  have heq : moment T k = moment S k * (r^(k+1))⁻¹ := by
    simp only [moment,T,Multiset.map_map,Function.comp_def,div_pow,← Complex.ofReal_pow,
      Complex.div_ofReal_re]
    simp only [div_eq_mul_inv,Multiset.sum_map_mul_right]
  rw [heq,← div_eq_mul_inv,lt_div_iff₀ (by positivity),mul_assoc,← mul_pow] at hk'
  have hu' : B ≤ 1/2*r := by linarith
  exact (not_le_of_gt hk') ((h k hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu' _) (by positivity)))

end
end GrowthEigen
