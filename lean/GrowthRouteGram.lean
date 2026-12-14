import GrowthAlignment

/-! A weighted frame estimate for detecting Fourier copy batches. -/
namespace GrowthRoute
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 τ α C : Type*} [RCLike 𝕜]
  [Fintype τ] [Fintype α] [Fintype C]

/-- Every off-diagonal pair must be observed in some orientation. -/
def Covers (tag : C → α → Finset α) : Prop :=
  ∀ x y, x ≠ y → ∃ c, y ∈ tag c x ∨ x ∈ tag c y

def score (Z : Matrix τ α 𝕜) (tag : C → α → Finset α) (c : C) : ℝ :=
  ∑ x, ∑ y ∈ tag c x, ‖(Zᴴ * Z) x y‖^2

theorem gram_switch (Z : Matrix τ α 𝕜) : ‖Zᴴ * Z‖^2 = ‖Z * Zᴴ‖^2 := by
  classical
  have he : ((‖Zᴴ * Z‖^2 : ℝ) : 𝕜) = ((‖Z * Zᴴ‖^2 : ℝ) : 𝕜) := by
    rw [← GrowthExact.square_trace, ← GrowthExact.square_trace,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc Zᴴ Z, trace_mul_comm Zᴴ, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  exact_mod_cast he

theorem gram_lower (g : τ → ℝ) (Z : Matrix τ α 𝕜)
    (hz : ∀ t x, ‖Z t x‖^2 = g t) :
    (Fintype.card α : ℝ)^2 * (∑ t, (g t)^2) ≤ ‖Zᴴ * Z‖^2 := by
  classical
  rw [gram_switch, GrowthAlignment.rowSquare, mul_sum]
  refine sum_le_sum fun t _ => le_trans ?_
    (single_le_sum (f := fun s => ‖(Z * Zᴴ) t s‖^2) (fun _ _ => sq_nonneg _) (mem_univ t))
  have he : (Z * Zᴴ) t t = (((Fintype.card α : ℝ) * g t : ℝ) : 𝕜) := by
    simp only [Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,RCLike.mul_conj, ← RCLike.ofReal_pow, hz]
    simp
  rw [he, RCLike.norm_ofReal, sq_abs, mul_pow]

theorem gram_cover (g : τ → ℝ) (Z : Matrix τ α 𝕜)
    (hz : ∀ t x, ‖Z t x‖^2 = g t)
    (tag : C → α → Finset α) (hc : Covers tag) :
    ‖Zᴴ * Z‖^2 ≤ (Fintype.card α : ℝ) * (∑ t, g t)^2 + 2 * ∑ c, score Z tag c := by
  classical
  let e (x y : α) := ‖(Zᴴ * Z) x y‖^2
  let obs (x y : α) := ∑ c, if y ∈ tag c x then e x y else 0
  have ho (x y : α) : 0 ≤ obs x y := by
    exact sum_nonneg fun c _ => by split <;> simp [e]
  have hall (x y : α) (h : ∃ c, y ∈ tag c x) : e x y ≤ obs x y := by
    obtain ⟨c,hc'⟩ := h
    unfold obs
    simpa [hc'] using single_le_sum (f := fun d => if y ∈ tag d x then e x y else 0)
      (fun _ _ => by split <;> simp [e]) (mem_univ c)
  have he (x y : α) : e x y = e y x := by
    have hh : (Zᴴ * Z)ᴴ = Zᴴ * Z := by simp
    dsimp [e]
    conv_lhs => rw [← hh, conjTranspose_apply, norm_star]
  have hd (x : α) : e x x = (∑ t, g t)^2 := by
    have hh : (Zᴴ * Z) x x = ((∑ t, g t : ℝ) : 𝕜) := by
      simp only [Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,RCLike.conj_mul, ← RCLike.ofReal_pow,hz]
      simp
    dsimp [e]
    rw [hh,RCLike.norm_ofReal,sq_abs]
  have hs : ∑ x, ∑ y, obs x y = ∑ c, score Z tag c := by
    simp only [obs,score,e]
    rw [sum_comm (γ := C)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [GrowthAlignment.rowSquare]
  calc
    _ ≤ ∑ x, ∑ y, ((if x = y then e x x else 0) + obs x y + obs y x) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · change e x y ≤ _
        subst y
        simp only [ite_true]
        linarith [ho x x]
      simp only [h, ↓reduceIte,zero_add]
      obtain ⟨c,hc'|hc'⟩ := hc x y h
      · exact le_add_of_le_of_nonneg (hall x y ⟨c,hc'⟩) (ho y x)
      · exact le_add_of_nonneg_of_le (ho x y) ((he x y).le.trans (hall y x ⟨c,hc'⟩))
    _ = _ := by
      simp only [sum_add_distrib,hd, sum_ite_eq, mem_univ, ite_true]
      rw [sum_comm (f := fun x y => obs y x),hs]
      simp only [sum_const,card_univ,nsmul_eq_mul]
      ring
end
end GrowthRoute
