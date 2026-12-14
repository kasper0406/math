import GrowthVolumeProbe

/-! Exact diagonal extraction from a subfamily by three local maps of
bounded Frobenius norm. No control on growth is assumed. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
variable {m : ℕ} (A B C : τ → Matrix ι ι 𝕜)
local notation "r" => (Fintype.card τ:ℝ)
local notation "L" => Fin (m+1)
local notation "W" => Matrix L (ι × ι) 𝕜
local notation "q" => (Fintype.card L:ℝ)

theorem extract (f : L → τ) (P Q H : L → U) (hp : ∀ i, Excludes (P i) A f i)
    (hq : ∀ i, Excludes (Q i) B f i) (hh : ∀ i, Excludes (H i) C f i)
    {d : ℝ} (hd : 0 < d)
    (hs : ∀ i, d < ‖applyP (P i) (A (f i))‖ * ‖applyP (Q i) (B (f i))‖ *
      ‖applyP (H i) (C (f i))‖) :
    Function.Injective f ∧ ∃ X Y Z : W, ‖X‖^2 ≤ q ∧ ‖Y‖^2 ≤ q ∧ ‖Z‖^2 ≤ q ∧
      (X ⊗ₖ (Y ⊗ₖ Z)) * (∑ i, column (A (f i)) (B (f i)) (C (f i))) =
        (d:𝕜) • diagVec L 𝕜 := by
  constructor
  · intro j i he
    by_contra hn
    have hu := hs i
    have hr := (hp i).2 j hn
    rw [he] at hr
    rw [hr,norm_zero,zero_mul,zero_mul] at hu
    exact hd.not_ge hu.le
  let a := fun i => d/(‖applyP (P i) (A (f i))‖ * ‖applyP (Q i) (B (f i))‖ *
      ‖applyP (H i) (C (f i))‖)
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 :=
    ⟨by unfold a; positivity,(div_le_one (hd.trans (hs i))).mpr (hs i).le⟩
  let o := fun _ : L => (1:ℝ)
  have ho (i) : 0 ≤ o i ∧ o i ≤ 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨_,_,_,probe_norm _ (tests_norm A f P a ha),probe_norm _ (tests_norm B f Q o ho),
    probe_norm _ (tests_norm C f H o ho),?_⟩
  rw [Matrix.mul_sum]
  ext ⟨i,j,k⟩ u : 1
  cases u
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · rw [eval,tests_eval A f P hp,tests_eval B f Q hq,tests_eval C f H hh,
      Matrix.smul_apply,smul_eq_mul,diagVec,of_apply]
    by_cases h : i=j
    · subst j
      by_cases h' : i=k
      · subst k
        simp only [ite_eq_left, and_self, o, one_mul,mul_one,← RCLike.ofReal_mul]
        have hv : a i * (‖applyP (P i) (A (f i))‖ * ‖applyP (Q i) (B (f i))‖ *
            ‖applyP (H i) (C (f i))‖) = d := div_mul_cancel₀ _ (hd.trans (hs i)).ne'
        rw [mul_assoc (a i),← mul_assoc ‖applyP (P i) (A (f i))‖,hv]
      · simp [h',Ne.symm h']
    · simp [h,Ne.symm h]
  · intro l _ hl
    rw [eval,tests_eval A f P hp,ite_eq_right (Ne.symm hl),zero_mul]
  · exact fun h => (h (mem_univ i)).elim

variable [Fintype τ]

theorem isolate (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {d : ℝ} (hd : 0 < d) (hs : d*r < n*(n^2-3*m)) :
    ∃ f : L → τ, Function.Injective f ∧ ∃ X Y Z : W,
      ‖X‖^2 ≤ q ∧ ‖Y‖^2 ≤ q ∧ ‖Z‖^2 ≤ q ∧
      (X ⊗ₖ (Y ⊗ₖ Z)) * (∑ i, column (A (f i)) (B (f i)) (C (f i))) =
        (d:𝕜) • diagVec L 𝕜 := by
  obtain ⟨f,h⟩ := robust A B C hid hd (le_refl 0) (m:=m) (by simpa using hs)
  choose P Q H hp hq hh he using h
  exact ⟨f,extract A B C f P Q H hp hq hh hd (by simpa using he)⟩

#print axioms isolate

end
end GrowthVolume
