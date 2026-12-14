import GrowthLensIndependent

/-! Independent matching of significantly correlated outputs with an
arbitrary prescribed graph of forbidden pairs. -/
namespace GrowthLens
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)

variable (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))

theorem matching (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ s, term (E s) (F s) (G s) = 1)
    (S : Finset (τ × σ)) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : S.card + (∑ t, g t) * (∑ s, h s) * ε < max (n^2 - m) 0 ^ 2) :
    ∃ J : Finset (τ × σ), J.card = m ∧
      (∀ p ∈ J, p ∉ S ∧ ε < corr A E p.1 p.2) ∧
      LinearIndependent 𝕜 (fun p : J => first B p.val) ∧
      LinearIndependent 𝕜 (fun p : J => second G p.val) := by
  classical
  have hw : Y * rows A g = T := exact_frame A B C (fun _ => 1) g ha (fun _ => one_mul _)
  have hv : Z * rows E h = T := exact_frame E F G (fun _ => 1) h he (fun _ => one_mul _)
  have hh : Y * (rows A g * (rows E h)ᴴ) * Zᴴ = T*Tᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hw,hv]
  let q := fun p : τ × σ => (if p ∈ S then (1:ℝ) else 0) + g p.1 * h p.2 * ε
  refine independent B C F G _ hh _ q ?_ ?_ m ?_
  · intro p
    unfold q growth
    split <;> positivity
  · intro p hp
    rw [entry]
    have hn : 0 ≤ g p.1 * h p.2 := by unfold growth; positivity
    unfold q
    split
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hn hε))
    · next hu =>
      rw [zero_add]
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt (fun hlt => hp ⟨hu,hlt⟩)) hn)
  · unfold q
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one,Fintype.sum_prod_type]
    simp only [← sum_mul,← mul_sum]
    exact hm

theorem distinct [DecidableEq τ] (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : Fintype.card τ + (∑ t, g t)^2 * ε < max (n^2 - m) 0 ^ 2) :
    ∃ J : Finset (τ × τ), J.card = m ∧
      (∀ p ∈ J, p.1 ≠ p.2 ∧ ε < corr A A p.1 p.2) ∧
      LinearIndependent 𝕜 (fun p : J => first B p.val) ∧
      LinearIndependent 𝕜 (fun p : J => second C p.val) := by
  have hs : ((univ : Finset τ).diag.card : ℝ) + (∑ t, g t) * (∑ t, g t) * ε <
      max (n^2 - m) 0 ^ 2 := by simpa [sq] using hm
  simpa only [Finset.mem_diag,mem_univ,true_and,ne_eq] using
    matching B C B C A A ha ha univ.diag m hε hs

#print axioms matching
#print axioms distinct
end
end GrowthLens
