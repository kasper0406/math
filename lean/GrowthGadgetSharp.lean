import GrowthGadget

/-!
Sharpness at the two natural copy budgets. The inexpensive matched-block
test ignores wrong first labels. Full separation checks those entries too.
-/
namespace GrowthGadget
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 σ ι τ : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype ι] [Fintype τ] [DecidableEq σ] [DecidableEq ι]

/-- Every output coefficient of a universal separation, including
the coefficients in all unwanted combinations of the three labels. -/
def Full (x : τ → Matrix Unit σ 𝕜) (Y Z : τ → σ → Matrix Unit (σ × ι) 𝕜) : Prop :=
  ∀ (a : σ → 𝕜) (g h l : σ) (i j : ι),
    (∑ r, ∑ k, a k * (x r () g * (Y r k () (h,i) * Z r k () (l,j)))) =
      if g = h ∧ h = l ∧ i = j then a h else 0

omit [Fintype ι] in
theorem Full.separates (x : τ → Matrix Unit σ 𝕜) (Y Z : τ → σ → Matrix Unit (σ × ι) 𝕜)
    (h : Full x Y Z) : Separates x Y Z := by
  intro a k i j
  simpa using h a k k k i j

/-- Coordinate row on a finite set. -/
def basis (p : σ) : Matrix Unit σ 𝕜 :=
  Matrix.of fun _ a => if p = a then 1 else 0

theorem basis_unit (p : σ) : ‖basis (𝕜 := 𝕜) p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [GrowthAlignment.rowSquare, basis, apply_ite norm, ite_pow]

/-- Give every first label coefficient one, and send source sector h
in copy r to the coordinate (h,r) in both other outputs. -/
def flat (_r : ι) : Matrix Unit σ 𝕜 := Matrix.of fun _ _ => 1

def dot (r : ι) (h : σ) : Matrix Unit (σ × ι) 𝕜 := basis (h,r)

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem flat_norm (r : ι) : ‖flat (𝕜 := 𝕜) (σ := σ) r‖^2 = (Fintype.card σ : ℝ) := by
  simp [GrowthAlignment.rowSquare, flat]

/-- Equality in the matched-block estimate with only one copy
per retained dot coordinate. No field extensions are needed. -/
theorem matched (𝕜 σ ι : Type*) [RCLike 𝕜] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] :
    ∃ (x : ι → Matrix Unit σ 𝕜) (Y : ι → σ → Matrix Unit (σ × ι) 𝕜),
      Separates x Y Y ∧
      ((Fintype.card σ : ℝ) * Fintype.card ι)^3 = cost x Y Y ^ 2 * Fintype.card ι := by
  refine ⟨flat, dot, ?_, ?_⟩
  · intro a h i j
    rw [sum_comm, sum_eq_single h]
    · simp [flat, dot, basis, mul_ite, eq_comm]
    · intro k _ hne
      simp [flat,dot,basis,hne]
    · simp
  · have hf : cost (flat : ι → Matrix Unit σ 𝕜) dot dot =
        (Fintype.card ι : ℝ) * (Fintype.card σ * Real.sqrt (Fintype.card σ)) := by
      have hh r : ‖flat (𝕜 := 𝕜) (σ := σ) (ι := ι) r‖ = Real.sqrt (Fintype.card σ) := by
        rw [← flat_norm (𝕜 := 𝕜) (σ := σ) r, Real.sqrt_sq (norm_nonneg _)]
      simp [cost, dot, basis_unit, hh]
    simp only [hf, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring

/-- One complete copy for each pair of a label and a dot coordinate. -/
theorem full (𝕜 σ ι : Type*) [RCLike 𝕜] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] :
    ∃ (x : σ × ι → Matrix Unit σ 𝕜) (Y : σ × ι → σ → Matrix Unit (σ × ι) 𝕜),
      Full x Y Y ∧ cost x Y Y = (Fintype.card σ : ℝ) * Fintype.card ι ∧
      ((Fintype.card σ : ℝ) * Fintype.card ι)^3 = cost x Y Y ^ 2 * Fintype.card (σ × ι) := by
  let x := fun p : σ × ι => basis (𝕜 := 𝕜) p.1
  let Y := fun (p : σ × ι) (h : σ) => if h = p.1 then basis (𝕜 := 𝕜) p else 0
  have hc : cost x Y Y = (Fintype.card σ : ℝ) * Fintype.card ι := by
    simp [cost, x, Y, basis_unit, mul_ite, apply_ite norm]
  refine ⟨x, Y, ?_, hc, ?_⟩
  · intro a g h l i j
    rw [sum_eq_single (h,i)]
    · rw [sum_eq_single h]
      · by_cases hg : g = h
        · simp [x,Y,basis,mul_ite,hg]
        · simp [x,Y,basis,hg,Ne.symm hg]
      · intro k _ hne
        simp [Y,hne]
      · simp
    · intro p _ hne
      apply sum_eq_zero
      intro k _
      by_cases hk : k = p.1
      · simp [Y,hk,basis,hne]
      · simp [Y,hk]
    · simp
  · rw [hc, Fintype.card_prod, Nat.cast_mul]
    ring

#print axioms matched
#print axioms full
end
end GrowthGadget
