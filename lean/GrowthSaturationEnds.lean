import GrowthSaturationExact

/-! Sharp examples at the two ends of the product allowance range. -/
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

theorem high (hn : 0 < n) {c : ℝ} (hc : 2 ≤ c) :
    IsGreatest (masses S 0 c) ((S.card:ℝ) / n^2) := by
  obtain ⟨p,hp,hu,hq,hs⟩ := (doubled S hn).1
  refine ⟨⟨p,hp,hu,fun t => ⟨(hq t).1,(hq t).2.trans
    (mul_le_mul_of_nonneg_right hc (by unfold growth; positivity))⟩,hs⟩,?_⟩
  intro z hz
  simpa using ceiling S 0 hn le_rfl c z hz

theorem uniform (hn : 0 < n) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hb : c*(1+r) ≤ 2) :
    IsGreatest (masses (∅ : Finset I) r c) (c*r) := by
  have he : ∑ p, ‖residual first second (third (∅ : Finset I) r) p‖^2 ≤
      n^3 * (1-r)^2 := by rw [relative _ r hn]; simp
  obtain ⟨p,hp,hu,hq,hs⟩ := large _ _ _ hn hc (by linarith : 0 ≤ 1-r)
    (by linarith) (by linarith) he
  rw [sub_sub_cancel] at hp
  have hf : ∀ z ∈ masses (∅ : Finset I) r c, z ≤ c*r := by
    simpa using ceiling (∅ : Finset I) r hn hr c
  have hm := hf _ ⟨p,rfl,hu,hq,hs⟩
  exact ⟨⟨p,le_antisymm hm hp,hp.trans hu,hq,hs⟩,fun _ hz => hf _ hz⟩

#print axioms high
#print axioms uniform

end
end GrowthSaturation
