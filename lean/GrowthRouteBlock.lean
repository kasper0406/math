import GrowthRouteGram
import GrowthSharedUniversal

/-! A block extraction inequality valid after arbitrary redecomposition. -/
namespace GrowthRoute
open Matrix Finset GrowthShared GrowthGadget
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 σ ι ρ τ α C H U : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype ι] [Fintype ρ] [Fintype τ] [Fintype α] [Fintype H] [Fintype U]

abbrev Out (𝕜 σ ι : Type*) := Atom 𝕜 σ (σ × ι) (σ × ι)

def part (h : σ) (u : Out 𝕜 σ ι) : Atom 𝕜 σ ι ι := ⟨u.x,retain h u.y,retain h u.z⟩

theorem norm_tensor (u : Atom 𝕜 σ ι ι) : ‖tensor u‖ = mass u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold mass; positivity)).mp
  simp only [tensor,mass,mul_pow, GrowthAlignment.rowSquare,Fintype.sum_prod_type,
    Fintype.sum_unique,kronecker_apply,norm_mul, ← mul_sum, ← sum_mul]

theorem sum_part (u : Out 𝕜 σ ι) : (∑ h, mass (part h u)) ≤ mass u := by
  have he (v : Row 𝕜 (σ × ι)) : (∑ h, ‖retain h v‖^2) = ‖v‖^2 := by
    simp [GrowthAlignment.rowSquare,Fintype.sum_prod_type,retain]
  simp only [part,mass,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← he,← he]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_block (v : ρ → Out 𝕜 σ ι) :
    (∑ h, ‖value (part h ∘ v)‖) ≤ growth v := by
  calc
    _ ≤ ∑ h, ∑ t, mass (part h (v t)) := by
      refine sum_le_sum fun h _ => ?_
      unfold value
      simpa only [Function.comp_apply,norm_tensor] using
        norm_sum_le univ (fun t => tensor (part h (v t)))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => sum_part (v t)

/-- These are standard coordinates of the entire output tensor, with matched
second and third labels. The first label is allowed to be different. -/
def entry (v : ρ → Out 𝕜 σ ι) (h : σ) (p : σ × ι × ι) : 𝕜 :=
  value v ((),(),()) (p.1,(h,p.2.1),(h,p.2.2))

theorem sum_entry (v : ρ → Out 𝕜 σ ι) (h : σ) :
    (∑ p, ‖entry v h p‖^2) = ‖value (part h ∘ v)‖^2 := by
  simp only [GrowthAlignment.rowSquare]
  simp [entry,Fintype.sum_prod_type,value_apply,part,retain]

structure Probe (tag : C → α → Finset α) (H U σ ι : Type*) where
  label : C → H → σ
  point : C → H → α → α × U → σ × ι × ι
  label_inj : ∀ c, Function.Injective (label c)
  point_inj : ∀ c h x, Set.InjOn (point c h x) {p | p.1 ∈ tag c x}

variable {tag : C → α → Finset α} (P : Probe tag H U σ ι)

/-- Coefficient tests only, with no restriction on the rank or support
of the terms producing each coefficient. -/
def Detects (Z : Matrix τ α 𝕜) (v : ρ → Out 𝕜 σ ι) (L : ℝ) : Prop :=
  ∀ c h x y, y ∈ tag c x → ∀ u,
    ‖(Zᴴ * Z) x y‖^2 ≤ L^2 * ‖entry v (P.label c h) (P.point c h x (y,u))‖^2

def observed (M : Matrix α α 𝕜) (tag : C → α → Finset α) (c : C) : ℝ :=
  ∑ x, ∑ y ∈ tag c x, ‖M x y‖^2

def Sees (M : Matrix α α 𝕜) (v : ρ → Out 𝕜 σ ι) (L : ℝ) : Prop :=
  ∀ c h x y, y ∈ tag c x → ∀ u,
    ‖M x y‖^2 ≤ L^2 * ‖entry v (P.label c h) (P.point c h x (y,u))‖^2

omit [Fintype H] in
theorem block_observed (M : Matrix α α 𝕜) (v : ρ → Out 𝕜 σ ι) (L : ℝ)
    (ht : Sees P M v L) (c : C) (h : H) :
    (Fintype.card U : ℝ) * observed M tag c ≤
      (Fintype.card α : ℝ) * L^2 * ‖value (part (P.label c h) ∘ v)‖^2 := by
  classical
  unfold observed
  have hc (z : ℝ) : (Fintype.card α : ℝ) * z = ∑ _ : α, z := by simp
  rw [mul_sum, mul_assoc (Fintype.card α : ℝ),← show (∑ _ : α, L^2 * ‖value (part (P.label c h) ∘ v)‖^2) = _ from (hc _).symm]
  refine sum_le_sum fun x _ => ?_
  let p := P.point c h x
  let S := (tag c x) ×ˢ (univ : Finset U)
  have hi : Set.InjOn p S := (P.point_inj c h x).mono fun _ hp => (mem_product.mp hp).1
  calc
    _ = ∑ t ∈ S, ‖M x t.1‖^2 := by
      simp [S,sum_product,mul_sum]
    _ ≤ ∑ t ∈ S, L^2 * ‖entry v (P.label c h) (p t)‖^2 :=
      sum_le_sum fun t ht' => ht c h x t.1 (mem_product.mp ht').1 t.2
    _ ≤ _ := by
      rw [← mul_sum, ← sum_entry, ← sum_image (f := fun t => ‖entry v (P.label c h) t‖^2) hi]
      exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)


theorem sum_squared {β : Type*} [Fintype β] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : β → ℝ) (hy : ∀ i, 0 ≤ y i) (h : ∀ i, a * (x i)^2 ≤ b * (y i)^2) :
    a * (∑ i, x i)^2 ≤ b * (∑ i, y i)^2 := by
  have he (i) : Real.sqrt a * x i ≤ Real.sqrt b * y i := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hy i))
    rw [mul_pow,mul_pow,Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact h i
  have he' := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum, ← mul_sum] at he'
  have he'' : Real.sqrt a * |∑ i, x i| ≤ Real.sqrt b * ∑ i, y i := by
    by_cases hpos : 0 ≤ ∑ i, x i
    · rwa [abs_of_nonneg hpos]
    rw [abs_of_neg (lt_of_not_ge hpos),← sum_neg_distrib,mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hy i))
    rw [mul_pow,mul_pow,Real.sq_sqrt ha, Real.sq_sqrt hb,neg_sq]
    exact h i
  have hh := pow_le_pow_left₀ (by positivity) he'' 2
  rwa [mul_pow,mul_pow,Real.sq_sqrt ha, Real.sq_sqrt hb,sq_abs] at hh

theorem growth_nn (v : ρ → Out 𝕜 σ ι) : 0 ≤ growth v :=
  sum_nonneg fun _ _ => by unfold mass; positivity

theorem label_observed (M : Matrix α α 𝕜) (v : ρ → Out 𝕜 σ ι) (L : ℝ)
    (ht : Sees P M v L) (c : C) :
    ((Fintype.card H : ℝ)^2 * Fintype.card U) * observed M tag c ≤
      (Fintype.card α : ℝ) * L^2 * (growth v)^2 := by
  classical
  have hs : 0 ≤ observed M tag c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he := sum_squared (a := (Fintype.card U : ℝ) * observed M tag c)
    (b := (Fintype.card α : ℝ) * L^2) (by positivity) (by positivity)
    (fun _ : H => 1) (fun h => ‖value (part (P.label c h) ∘ v)‖)
    (fun _ => norm_nonneg _) (fun h => by simpa using block_observed P M v L ht c h)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  rw [mul_right_comm _ (observed M tag c), mul_comm _ ((Fintype.card H : ℝ)^2)] at he
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => norm_nonneg _) ?_ 2) (by positivity))
  rw [← sum_image (f := fun h => ‖value (part h ∘ v)‖) (P.label_inj c).injOn]
  exact (sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans (norm_block v)

theorem label_score (Z : Matrix τ α 𝕜) (v : ρ → Out 𝕜 σ ι) (L : ℝ)
    (ht : Detects P Z v L) (c : C) :
    ((Fintype.card H : ℝ)^2 * Fintype.card U) * score Z tag c ≤
      (Fintype.card α : ℝ) * L^2 * (growth v)^2 :=
  label_observed P (Zᴴ * Z) v L ht c

end
end GrowthRoute
