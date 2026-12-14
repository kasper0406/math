import GrowthSpillRank
import GrowthCircuit

/-! Trace and diagonal estimates with arbitrary low-rank off-diagonal corrections. -/
namespace GrowthPulse
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def diagMass (A : Matrix I I ℂ) : ℝ := ∑ p, ‖A p p‖^2

def off (A : Matrix I I ℂ) : ℝ :=
  ∑ p, ∑ q, if p=q then 0 else ‖A p q‖^2

theorem norm_sq (M : Matrix I I ℂ) : ‖M‖^2 = ∑ p, ∑ q, ‖M p q‖^2 := by
  have he := congrArg RCLike.re (GrowthExact.square_trace M)
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,
    RCLike.mul_conj,← RCLike.ofReal_pow,map_sum,RCLike.ofReal_re] at he
  exact he.symm

theorem decompose (M : Matrix I I ℂ) : ‖M‖^2 = diagMass M + off M := by
  rw [norm_sq,diagMass,off,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have he : ‖M p p‖^2 = ∑ q, if p=q then ‖M p q‖^2 else 0 := by simp
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : p=q <;> simp [h]

theorem mass_rank (M : Matrix I I ℂ) (hm : ∀ i, ‖M i i‖ ≤ 1) :
    diagMass M ≤ M.rank + off M := by
  let D := diagonal (fun i => (starRingEnd ℂ) (M i i))
  have ht : diagMass M = RCLike.re (D*M).trace := by
    simp only [D,diagMass,trace,diag_apply,diagonal_mul,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm,RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]
  have hn : ‖D*M‖^2 ≤ ‖M‖^2 := by
    rw [norm_sq,norm_sq]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simp only [D,diagonal_mul,norm_mul,RCLike.norm_conj]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hm i)) 2
  have hd : 0 ≤ diagMass M := by unfold diagMass; positivity
  have hh := (GrowthSpreadNext.trace_rank _ hd ht.le).trans (mul_le_mul
    (Nat.cast_le.mpr (rank_mul_le_right D M)) hn (sq_nonneg _) (by positivity))
  rw [decompose] at hh
  have hb : 0 ≤ off M := by
    unfold off
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < diagMass M by linarith),
    mul_nonneg hb (show 0 ≤ diagMass M - M.rank by linarith)]

theorem joint (M : J → Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hs : t ≤ ∑ j, RCLike.re (M j).trace) :
    t^2 ≤ (∑ j, ((M j).rank:ℝ)) * ∑ j, ‖M j‖^2 := by
  let a j := Real.sqrt ((M j).rank:ℝ)
  let b j := ‖M j‖
  have hh (j) : RCLike.re (M j).trace ≤ a j*b j := by
    by_cases h : 0 ≤ RCLike.re (M j).trace
    · have he := GrowthSpreadNext.trace_rank (M j) h le_rfl
      apply le_of_sq_le_sq _ (by unfold a b; positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ ((M j).rank:ℝ))]
      exact he
    exact le_trans (le_of_not_ge h) (by unfold a b; positivity)
  have hc := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [a,Real.sq_sqrt (Nat.cast_nonneg _)] at hc
  exact le_trans (pow_le_pow_left₀ ht (hs.trans (sum_le_sum fun j _ => hh j)) 2) hc

theorem repair (M L : J → Matrix I I ℂ)
    (hm : ∀ j p, ‖M j p p‖ ≤ 1) (hl : ∀ j p, L j p p = 0)
    {r t : ℝ} (hr : ∀ j, ((M j).rank:ℝ) ≤ r)
    (ht : 0 ≤ t) (hs : t ≤ ∑ j, RCLike.re (M j).trace) :
    let k := Fintype.card J * r + ∑ j, ((L j).rank:ℝ)
    let e := ∑ j, off (M j + L j)
    (∑ j, diagMass (M j)) ≤ k + e ∧
    t^2 ≤ k * ((∑ j, diagMass (M j)) + e) := by
  intro k e
  have he (j) : diagMass (M j + L j) = diagMass (M j) := by
    simp [diagMass,hl]
  have hk : ∑ j, ((M j + L j).rank:ℝ) ≤ k := by
    have hh (j) : ((M j + L j).rank:ℝ) ≤ r + ((L j).rank:ℝ) := by
      have h := Nat.cast_le (α:=ℝ) |>.mpr (GrowthSpill.rank_add (M j) (L j))
      rw [Nat.cast_add] at h
      exact h.trans (add_le_add_left (hr j) _)
    simpa [k,sum_add_distrib] using sum_le_sum (s:=univ) (fun j _ => hh j)
  constructor
  · have hh (j) := mass_rank (M j + L j) (by simp [hl,hm])
    have hv := sum_le_sum (s:=univ) (fun j _ => hh j)
    simp only [he,sum_add_distrib] at hv
    exact hv.trans (add_le_add_left hk _)
  · have hh := joint (fun j => M j + L j) ht (by simpa [trace,hl] using hs)
    have hv := hh.trans (mul_le_mul_of_nonneg_right hk (by positivity))
    simpa only [decompose,he,sum_add_distrib] using hv

#print axioms mass_rank
#print axioms joint
#print axioms repair
end
end GrowthPulse
