import GrowthGauge
import GrowthCut

/-! Independent and common changes of coordinates in exact multiplication. -/
namespace GrowthGauge
open GrowthExact GrowthCut Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

structure Wires (ι 𝕜 : Type*) [Fintype ι] [DecidableEq ι] [RCLike 𝕜] where
  x : Matrix ι ι 𝕜
  y : Matrix ι ι 𝕜
  z : Matrix ι ι 𝕜
  hx : IsUnit x.det
  hy : IsUnit y.det
  hz : IsUnit z.det

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜

def ident : Wires ι 𝕜 := ⟨1,1,1,by simp,by simp,by simp⟩

def cost (w : Wires ι 𝕜) (A B C : M) : ℝ :=
  ‖w.x * A * w.y⁻¹‖ * ‖w.y * B * w.z⁻¹‖ * ‖w.z * C * w.x⁻¹‖

def costs (A B C : τ → M) : Set ℝ :=
  Set.range fun w : τ → Wires ι 𝕜 => ∑ i, cost (w i) (A i) (B i) (C i)

def changed (w : Wires ι 𝕜) (A B C : M) :=
  term (w.x * A * w.y⁻¹) (w.y * B * w.z⁻¹) (w.z * C * w.x⁻¹)

omit [DecidableEq ι] in
theorem right_action (X Y Z A B C : M) :
    term A B C * (X ⊗ₖ (Y ⊗ₖ Z)) = term (A * Y) (B * Z) (C * X) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, term_apply, kroneckerMap_apply,
    Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro r _
  ring

theorem conjugate (w : Wires ι 𝕜) (A B C : M) :
    changed w A B C = (w.x ⊗ₖ (w.y ⊗ₖ w.z)) * term A B C *
      (w.x⁻¹ ⊗ₖ (w.y⁻¹ ⊗ₖ w.z⁻¹)) := by
  rw [term_act, right_action, changed]

theorem trace_changed (w : Wires ι 𝕜) (A B C : M) :
    (changed w A B C).trace = (term A B C).trace := by
  rw [conjugate, trace_mul_cycle, ← mul_kronecker_mul, ← mul_kronecker_mul,
    nonsing_inv_mul _ w.hx, nonsing_inv_mul _ w.hy, nonsing_inv_mul _ w.hz,
    one_kronecker_one, one_kronecker_one, Matrix.one_mul]

theorem common_exact (w : Wires ι 𝕜) (A B C : τ → M)
    (hid : ∑ i, term (A i) (B i) (C i) = 1) :
    ∑ i, changed w (A i) (B i) (C i) = 1 := by
  simp only [conjugate, ← Finset.sum_mul, ← Finset.mul_sum, hid, Matrix.mul_one,
    ← mul_kronecker_mul, mul_nonsing_inv _ w.hx, mul_nonsing_inv _ w.hy,
    mul_nonsing_inv _ w.hz, one_kronecker_one]

theorem cost_bound (w : Wires ι 𝕜) (A B C : M) :
    RCLike.re (term A B C).trace ≤ cost w A B C := by
  rw [← trace_changed w]
  exact tri _ _ _

theorem lower (A B C : τ → M) (hid : ∑ i, term (A i) (B i) (C i) = 1) :
    (Fintype.card ι : ℝ)^3 ∈ lowerBounds (costs A B C) := by
  rintro _ ⟨w,rfl⟩
  have he := congrArg (fun Z => RCLike.re (Matrix.trace Z)) hid
  simp only [trace_sum, map_sum, trace_one, RCLike.natCast_re] at he
  refine le_trans ?_ (sum_le_sum fun i _ => cost_bound (w i) (A i) (B i) (C i))
  rw [he, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem one_norm_sq (I : Type*) [Fintype I] [DecidableEq I] (K : Type*) [RCLike K] :
    ‖(1 : Matrix I I K)‖^2 = (Fintype.card I : ℝ) := by
  have h := congrArg RCLike.re (square_trace (1 : Matrix I I K))
  simpa only [conjTranspose_one, Matrix.one_mul, trace_one, RCLike.natCast_re,
    RCLike.ofReal_re] using h.symm

theorem residual (T : M) :
    ‖1 - T‖^2 = Fintype.card ι + ‖T‖^2 - 2*RCLike.re T.trace := by
  rw [sub_eq_add_neg, GrowthCut.add_sq, norm_neg, one_norm_sq, Matrix.one_mul, conjTranspose_neg,
    trace_neg, map_neg, trace_conjTranspose, RCLike.star_def, RCLike.conj_re]
  ring

theorem reference (p : ι) :
    let E : M := Matrix.single p p 1
    let A := (Fintype.card ι : 𝕜)^3 • E
    RCLike.re (term A E E).trace = (Fintype.card ι : ℝ)^3 ∧
    cost ident A E E = (Fintype.card ι : ℝ)^3 := by
  intro E A
  have he : ‖E‖ = 1 := by
    have hh := congrArg RCLike.re (square_trace E)
    simp [E, single_mul_single_same] at hh
    nlinarith [norm_nonneg E]
  constructor
  · rw [term_trace]
    simp [A, E, single_mul_single_same, ← Nat.cast_pow]
  · simp [cost, ident, A, norm_smul, he, ← Nat.cast_pow]

/-- If one summand has the entire trace, even the best common changes
incur a cost of at least N + sqrt (N² - N). -/
theorem common_lower (A B C : Option τ → M) (hid : ∑ i, term (A i) (B i) (C i) = 1)
    (ht : RCLike.re (term (A none) (B none) (C none)).trace = (Fintype.card ι : ℝ)^3)
    (w : Wires ι 𝕜) :
    let N := (Fintype.card ι : ℝ)^3
    N + Real.sqrt (N^2 - N) ≤ ∑ i, cost w (A i) (B i) (C i) := by
  intro N
  let T i := changed w (A i) (B i) (C i)
  have hc : ∀ i, cost w (A i) (B i) (C i) = ‖T i‖ := fun i =>
    (term_norm _ _ _).symm
  have hl : N ≤ ‖T none‖ := by
    rw [← hc]
    exact ht.ge.trans (cost_bound w (A none) (B none) (C none))
  have he : ∑ i, T i = 1 := common_exact w A B C hid
  rw [Fintype.sum_option, add_comm, ← eq_sub_iff_add_eq] at he
  simp only [hc, Fintype.sum_option]
  refine add_le_add hl (le_trans ?_ (norm_sum_le _ (fun i => T (some i))))
  rw [he, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have htr : RCLike.re (T none).trace = N := by unfold T; rw [trace_changed, ht]
  rw [residual, htr, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hn : (Fintype.card ι : ℝ) * (Fintype.card ι * (Fintype.card ι : ℝ)) = N := by
    unfold N
    ring
  rw [hn]
  linarith only [pow_le_pow_left₀ (show 0 ≤ N by unfold N; positivity) hl 2]

theorem separate (A B C : Option τ → M)
    (hid : ∑ i, term (A i) (B i) (C i) = 1)
    (h0 : cost ident (A none) (B none) (C none) = (Fintype.card ι : ℝ)^3)
    (hn : ∀ i, IsNilpotent (A (some i) * (B (some i) * C (some i)))) :
    IsGLB (costs A B C) ((Fintype.card ι : ℝ)^3) := by
  refine ⟨lower _ _ _ hid, ?_⟩
  intro b hb
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (Fintype.card τ + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he (i : τ) : ∃ w : Wires ι 𝕜, cost w (A (some i)) (B (some i)) (C (some i)) < δ := by
    obtain ⟨X,Y,Z,hx,hy,hz,hc⟩ := shrink (hn i) hd
    exact ⟨⟨X,Y,Z,hx,hy,hz⟩,hc⟩
  choose w hw using he
  let v : Option τ → Wires ι 𝕜 := fun i => i.elim ident w
  refine le_trans (hb (show (∑ i, cost (v i) (A i) (B i) (C i)) ∈ costs A B C from ⟨v,rfl⟩)) ?_
  rw [Fintype.sum_option]
  apply add_le_add h0.le
  refine le_trans (sum_le_sum (s := univ) (fun i _ => (hw i).le)) ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hc : (Fintype.card τ + 1 : ℝ) * δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [hc, hd]

#print axioms common_exact
#print axioms common_lower
#print axioms separate
end
end GrowthGauge
