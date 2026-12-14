import GrowthFusionRecompile

/-! A factorized description of each shared batch before recompilation. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthRoute
noncomputable section

variable {𝕜 H I ρ A : Type} [RCLike 𝕜] [Fintype H] [Fintype I] [DecidableEq I]
  [Fintype ρ] [Fintype A]

def Routed (β : Type) [Fintype β] (v : ρ → Out 𝕜 H I) : Prop :=
  ∃ (X : β → H → 𝕜) (Y Z : β → H → I → 𝕜), ∀ h j i k,
    entry v h (j,i,k) = ∑ t, X t j * (Y t h i * Z t h k)

omit [DecidableEq I] in
theorem Routed.ranks {β : Type} [Fintype β] {v : ρ → Out 𝕜 H I} (hv : Routed β v) :
    (shared v).rank ≤ Fintype.card β ∧ ∀ h, (matched v h).rank ≤ Fintype.card β := by
  obtain ⟨X,Y,Z,he⟩ := hv
  constructor
  · let U : Matrix H β 𝕜 := Matrix.of fun j t => X t j
    let V : Matrix β (H × I × I) 𝕜 := Matrix.of fun t p => Y t p.1 p.2.1 * Z t p.1 p.2.2
    have hu : shared v = U * V := by
      ext j ⟨h,i,k⟩
      simp only [shared,Matrix.of_apply,he,U,V,Matrix.mul_apply]
    rw [hu]
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  · intro h
    let U : Matrix I β 𝕜 := Matrix.of fun i t => X t h * Y t h i
    let V : Matrix β I 𝕜 := Matrix.of fun t k => Z t h k
    have hu : matched v h = U * V := by
      ext i k
      simp only [matched,Matrix.of_apply,he,U,V,Matrix.mul_apply,mul_assoc]
    rw [hu]
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

theorem maps (β : A → Type) [∀ a, Fintype (β a)] (v : A → ρ → Out 𝕜 H I)
    (hv : ∀ a, Routed (β a) (v a)) (hid : ∀ h, ∑ a, matched (v a) h = 1) :
    ((Fintype.card H : ℝ) * Fintype.card I)^3 ≤
      (∑ a, growth (v a))^2 * ∑ a, (Fintype.card (β a) : ℝ)^2 :=
  sizes v (fun a => Fintype.card (β a)) (fun a => (hv a).ranks.1)
    (fun a => (hv a).ranks.2) hid

#print axioms maps
end
end GrowthFusion
