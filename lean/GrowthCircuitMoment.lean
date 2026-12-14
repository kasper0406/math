import GrowthBatchSign

/-! A finite sign-moment estimate by a single-coordinate flip.
No probabilistic independence of different matrix entries is needed. -/
namespace GrowthCircuit
open Finset GrowthBatch
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

def total (x : H → ℝ) (e : Sign H) := ∑ i, sgn ℝ e i * x i

theorem flip (x : H → ℝ) (i : H) (e : Sign H) :
    total x e - total x (flipAt i e) = 2 * (sgn ℝ e i * x i) := by
  rw [total,total,← sum_sub_distrib,sum_eq_single i]
  · change sgn ℝ e i * x i - sgn ℝ (toggle i e) i * x i = _
    simp only [sgn,toggle,ite_true]
    cases e i <;> norm_num <;> ring
  · intro j _ hj
    change sgn ℝ e j * x j - sgn ℝ (toggle i e) j * x j = _
    simp [sgn,toggle,hj]
  · simp

omit [Fintype H] [DecidableEq H] in
theorem sign_abs (i : H) (e : Sign H) : |sgn ℝ e i| = 1 := by
  unfold sgn
  split <;> norm_num

theorem coord (x : H → ℝ) (i : H) (p : ℕ) :
    ∑ e, sgn ℝ e i * x i * total x e ^ (2*p+1) ≤
      (2*((2*p+1:ℕ):ℝ)) * x i ^ 2 * ∑ e, total x e ^ (2*p) := by
  let f (e : Sign H) := sgn ℝ e i * x i * total x e ^ (2*p+1)
  let g (e : Sign H) := total x e ^ (2*p)
  let c := (2*((2*p+1:ℕ):ℝ)) * x i ^ 2
  have he (e) : f e + f (flipAt i e) ≤ c * (g e + g (flipAt i e)) := by
    have hs : sgn ℝ (flipAt i e) i = -sgn ℝ e i := by
      change sgn ℝ (toggle i e) i = _
      simp only [sgn,toggle,ite_true]
      cases e i <;> norm_num
    have hm : max |total x e| |total x (flipAt i e)| ^ (2*p)
        ≤ g e + g (flipAt i e) := by
      have hh (e) : |total x e|^(2*p) = g e := by
        unfold g; rw [pow_mul,pow_mul,sq_abs]
      have h0 (e) : 0 ≤ g e := (hh e) ▸ (by positivity : 0 ≤ |total x e|^(2*p))
      rcases le_total |total x e| |total x (flipAt i e)| with h|h
      · rw [max_eq_right h,hh]; exact le_add_of_nonneg_left (h0 _)
      · rw [max_eq_left h,hh]; exact le_add_of_nonneg_right (h0 _)
    unfold f
    rw [hs,neg_mul,neg_mul,← sub_eq_add_neg,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,sign_abs,one_mul]
    have hp := abs_pow_sub_pow_le (total x e) (total x (flipAt i e)) (2*p+1)
    rw [flip,abs_mul,abs_mul,sign_abs,one_mul,Nat.add_sub_cancel,abs_of_pos (by norm_num : (0:ℝ)<2)] at hp
    apply (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by unfold c; positivity : 0 ≤ c))
    unfold c
    rw [← sq_abs (x i)]
    exact le_of_eq (by ring)
  have ht := sum_le_sum (s := univ) (fun e _ => he e)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,Equiv.sum_comp (flipAt i) f,
    Equiv.sum_comp (flipAt i) g] at ht
  change (∑ e, f e) ≤ c * ∑ e, g e
  linarith

def moment : ℕ → ℝ
  | 0 => 1
  | p+1 => 2*((2*p+1:ℕ):ℝ) * moment p

theorem moment_pos (p : ℕ) : 0 < moment p := by
  induction p with
  | zero => norm_num [moment]
  | succ p ih => rw [moment]; positivity

theorem khintchine (x : H → ℝ) (p : ℕ) :
    ∑ e, total x e ^ (2*p) ≤
      moment p * Fintype.card (Sign H) * (∑ i, x i ^ 2)^p := by
  induction p with
  | zero => simp [moment]
  | succ p ih =>
    have he (e) : total x e ^ (2*(p+1)) = ∑ i, sgn ℝ e i * x i * total x e ^ (2*p+1) := by
      rw [← sum_mul,show 2*(p+1)=2*p+1+1 by omega,pow_succ']
      rfl
    simp only [he]
    rw [sum_comm]
    apply (sum_le_sum (fun i _ => coord x i p)).trans
    rw [← sum_mul,← mul_sum]
    apply (mul_le_mul_of_nonneg_left ih (by positivity :
      0 ≤ (2*((2*p+1:ℕ):ℝ)) * ∑ i, x i^2)).trans
    rw [moment,pow_succ]
    exact le_of_eq (by ring)

#print axioms khintchine
end
end GrowthCircuit
