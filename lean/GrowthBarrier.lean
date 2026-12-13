import GrowthMetric
import GrowthIrredundant
import GrowthAlgorithm

/-! Barriers to summing separate lower bounds on individual terms.
The uniform-trace and linearly independent outputs are different formulas. -/

namespace GrowthGauge
open GrowthExact GrowthPositive GrowthAlgorithm Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜

/-- Any lower bound valid term by term under all independent wire changes
is bounded in sum by the independent infimum. -/
theorem individual {A B C : τ → M} {N : ℝ} (h : IsGLB (costs A B C) N)
    (f : τ → M → M → M → ℝ)
    (hf : ∀ i w, f i (A i) (B i) (C i) ≤ cost w (A i) (B i) (C i)) :
    ∑ i, f i (A i) (B i) (C i) ≤ N := by
  apply h.2
  rintro _ ⟨w,rfl⟩
  exact sum_le_sum fun i _ => hf i (w i)

/-- A sufficient local hypothesis is invariance and domination by
ordinary Frobenius growth on all triples. -/
theorem invariant {A B C : τ → M} {N : ℝ} (h : IsGLB (costs A B C) N)
    (f : M → M → M → ℝ)
    (hf : ∀ X Y Z, f X Y Z ≤ ‖X‖ * ‖Y‖ * ‖Z‖)
    (hi : ∀ (w : Wires ι 𝕜) X Y Z,
      f (w.x*X*w.y⁻¹) (w.y*Y*w.z⁻¹) (w.z*Z*w.x⁻¹) = f X Y Z) :
    ∑ i, f (A i) (B i) (C i) ≤ N := by
  apply individual h (fun _ => f)
  intro i w
  rw [← hi w]
  exact hf _ _ _

private theorem close_bound {b N : ℝ} (hN : 0 ≤ N)
    (h : ∀ ε : ℝ, 0 < ε → b ≤ N*(1+ε)^3) : b ≤ N := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min 1 (δ / (7*N + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := min_le_left _ _
  have hs : (1+ε)^3 ≤ 1 + 7*ε := by
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he1),
      mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr he1)]
  have he2 := (le_div_iff₀ (by positivity : 0 < 7*N+1)).mp
    (show ε ≤ δ/(7*N+1) from min_le_right _ _)
  exact (h ε he).trans ((mul_le_mul_of_nonneg_left hs hN).trans (by linarith))

theorem uniform_cost {A B C : τ → M} (hid : ∑ i, term (A i) (B i) (C i) = 1)
    {h : ℝ} (hh : 0 < h) (hs : ∀ i, Settles (h : 𝕜) (A i * (B i * C i))) :
    IsGLB (costs A B C) ((Fintype.card ι : ℝ)^3) := by
  have he : ∑ _i : τ, h = (Fintype.card ι : ℝ)^3 := by
    have hc := congrArg (fun T => RCLike.re (Matrix.trace T)) hid
    simp only [trace_sum, map_sum, trace_one, RCLike.natCast_re, term_trace,
      (fun i => (hs i).1), RCLike.ofReal_re] at hc
    rw [hc, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    ring
  refine ⟨lower _ _ _ hid,?_⟩
  intro b hb
  apply close_bound (by positivity)
  intro ε hε
  choose w hw using fun i => near hh (hs i) hε
  apply le_trans (hb (show (∑ i, cost (w i) (A i) (B i) (C i)) ∈ costs A B C from ⟨w,rfl⟩))
  apply (sum_le_sum (s := univ) (fun i _ => hw i)).trans
  rw [← Finset.sum_mul, he]

/-- At exactly 20R terms every trace can be made the same positive
number. The independent lower bound equals the nuclear floor. -/
theorem uniform (p : ι) (A B O : τ → M) (hc : Computes A B O) :
    let N := (Fintype.card ι : ℝ)^3
    let h := N / (20 * (Fintype.card τ : ℝ))
    ∃ X Y Z : τ × Bool × Bool × Fin 5 → M,
      Fintype.card (τ × Bool × Bool × Fin 5) = 20 * Fintype.card τ ∧
      0 < h ∧ (∀ t, Settles (h : 𝕜) (X t * (Y t * Z t))) ∧
      Computes X Y (fun t => (Z t)ᵀ) ∧ IsGLB (costs X Y Z) N := by
  intro N h
  have hid := coefficients A B O hc
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p⟩
  have hr : 0 < Fintype.card τ := by
    by_contra! h
    let _inst := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have he := congrArg (fun T => T (p,p,p) (p,p,p)) hid
    simp at he
  have hp : 0 < h := by unfold h N; positivity
  have hh : (20 * (Fintype.card τ : 𝕜)) * (h : 𝕜) = (Fintype.card ι : 𝕜)^3 := by
    have he : (20 * (Fintype.card τ : ℝ)) * h = N := mul_div_cancel₀ _ (by positivity)
    simpa only [N,RCLike.ofReal_mul, RCLike.ofReal_natCast, RCLike.ofReal_pow,
      RCLike.ofReal_ofNat] using congrArg (RCLike.ofReal (K := 𝕜)) he
  obtain ⟨X,Y,Z,hs,he⟩ := GrowthPositive.formula p _ _ _ hid _ hh
  refine ⟨X,Y,Z,?_,hp,hs,?_,uniform_cost he hp hs⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
  · apply (computes_iff _ _ _).mpr
    simpa only [transpose_transpose] using he

/-- At most 20R+1 terms suffice for an independent family exhibiting
a gap between separate and shared wire changes. -/
theorem independent (p : ι) (A B O : τ → M) (hc : Computes A B O) :
    let N := (Fintype.card ι : ℝ)^3
    ∃ (s : Finset (τ × Bool × Bool × Fin 5)) (X Y Z : Option s → M),
      Fintype.card (Option s) ≤ 20 * Fintype.card τ + 1 ∧
      Computes X Y (fun t => (Z t)ᵀ) ∧
      LinearIndependent 𝕜 (fun i => term (X i) (Y i) (Z i)) ∧
      IsGLB (costs X Y Z) N ∧
      ∀ w : Wires ι 𝕜, N + Real.sqrt (N^2 - N) ≤ ∑ t, cost w (X t) (Y t) (Z t) := by
  intro N
  obtain ⟨s,X,Y,Z,hX,hY,hZ,hn,hs,hi,hcard⟩ :=
    GrowthIrredundant.formula p _ _ _ (coefficients A B O hc)
  refine ⟨s,X,Y,Z,hcard,?_,hi,separate X Y Z hs ?_ hn,common_lower X Y Z hs ?_⟩
  · apply (computes_iff _ _ _).mpr
    simpa only [transpose_transpose] using hs
  · rw [hX,hY,hZ]
    exact (reference (𝕜 := 𝕜) p).2
  · rw [hX,hY,hZ]
    exact (reference (𝕜 := 𝕜) p).1

#print axioms individual
#print axioms invariant
#print axioms uniform
#print axioms independent
end
end GrowthGauge
