import GrowthSaturation

/-! Any candidate measure for these lists must pay for the unscaled
coordinates by dimension and the rest by their individual products. -/
namespace GrowthSaturation
open Matrix GrowthTriple GrowthExact GrowthFilter Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "R" => (ι × ι) × ι
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
local notation "M" => Matrix ι ι ℂ
variable (S : Finset (ι × ι)) (r : ℝ)

local notation "J" => Finset.product S (univ : Finset ι)
local notation "g" => (fun t => growth (first t) (second t) (third S r t))
local notation "a" => (1 - (S.card:ℝ) / n^2)

theorem width : GrowthFraction.dim (flat first) J ≤ S.card := by
  apply le_trans _ (GrowthFraction.card (flat unit) S)
  unfold GrowthFraction.dim GrowthFraction.space
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t.1,(mem_product.mp ht).1,rfl⟩

theorem upper (hn : 0 < n) (hr : 0 ≤ r) (c : ℝ)
    (p : R → ℝ) (hp : ∀ t, n^3 * p t ≤ c * g t)
    (hs : n^2 * (∑ t ∈ J, p t) ≤ GrowthFraction.dim (flat first) J) :
    (∑ t, p t) ≤ 1 - a * (1 - c * r) := by
  have ht (t : R) (h : t ∈ Jᶜ) : p t ≤ c * r / n^3 := by
    have hu : t.1 ∉ S := fun hh => mem_compl.mp h (mem_product.mpr ⟨hh,mem_univ _⟩)
    rw [le_div_iff₀ (by positivity),mul_comm]
    simpa [value S r hr,weight,hu] using hp t
  have hh : (∑ t ∈ J, p t) ≤ S.card / n^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hs.trans (width S)
  rw [← sum_add_sum_compl J]
  refine (add_le_add hh (sum_le_sum ht)).trans_eq ?_
  have hj : Finset.card J = S.card * Fintype.card ι := by
    change (S ×ˢ (univ : Finset ι)).card = _
    rw [card_product,card_univ]
  rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),hj,Fintype.card_prod,Fintype.card_prod]
  simp only [Nat.cast_mul]
  field_simp
  ring

theorem relative (hn : 0 < n) :
    ∑ p, ‖residual first second (third S r) p‖^2 = n^3 * (a * (1-r)^2) := by
  rw [error_sum]
  field_simp

#print axioms width
#print axioms upper
#print axioms relative

end
end GrowthSaturation
