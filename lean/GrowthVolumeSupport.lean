import GrowthVolumeJoint
import GrowthVolumeTrace
import GrowthFusionGeometry

/-! No directions are lost on the positive-probability labels. -/
namespace GrowthVolumeLaw
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (A : τ → Matrix ι ι ℂ) (w : τ → ℝ)

open GrowthFusion.Filter
variable (B C : τ → Matrix ι ι ℂ) {p : τ → ℝ} {b : ℝ}
  (hp : Witness A B C p b)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def Dense (p : τ → ℝ) :=
  ∀ s : Finset τ, n^2 * (∑ i ∈ s, p i) ≤ dim (flat A) s

theorem support (hu : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ p i)
    (hs : ∀ i, 0 < p i → 0 < w i) (hd : Dense A p) : 0 < vol A w := by
  let S := univ.filter (fun t => 0 < p t)
  have he : ∑ i ∈ S, p i = 1 := by
    refine Eq.trans (sum_subset (subset_univ S) fun i _ h => ?_) hu
    exact le_antisymm (not_lt.mp (fun h' => h (mem_filter.mpr ⟨mem_univ i,h'⟩))) (hq i)
  apply positive A w S (fun t h => hs t (mem_filter.mp h).2)
  apply le_antisymm
  · have hh := Submodule.finrank_le (space (flat A) S)
    rw [Module.finrank_pi,Fintype.card_prod] at hh
    unfold dim
    rw [sq]
    exact_mod_cast hh
  simpa only [he,mul_one] using hd S

omit [DecidableEq ι] in
theorem entropy_floor (hn : 0 < n) (hu : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ p i)
    (hd : Dense A p) : 2*log n ≤ entropy p := by
  have he (t : τ) : n^2 * p t ≤ 1 := by
    simpa using (hd {t}).trans (GrowthFraction.card (flat A) {t})
  have hh := GrowthFraction.lower (pow_pos hn 2) hu (c:=fun _ => 1)
    (fun t => ⟨hq t,he t⟩)
  simpa [log_pow] using hh

include hp in
theorem sizes :
    ∀ t, 0 < p t → 0 < ‖A t‖ ∧ 0 < ‖B t‖ ∧ 0 < ‖C t‖ := by
  intro t ht
  have hg := (hp.2.2 1 1 1 (by simp) (by simp) (by simp)).1 t ht
  simp only [GrowthFilter.original,GrowthExact.growth] at hg
  have h := pos_of_mul_pos_left hg (by positivity)
  exact ⟨pos_of_mul_pos_left h (by positivity),pos_of_mul_pos_right h (by positivity),
    pos_of_mul_pos_right hg (by positivity)⟩

include hp in
theorem volumes (hn : 0 < n) (x y z : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    (hs : ∀ t, 0 < p t → 0 < x t ∧ 0 < y t ∧ 0 < z t) :
    0 < vol A x ∧ 0 < vol B y ∧ 0 < vol C z ∧
    entropy p + price x p + price y p + price z p + 2 * (b-3*log n) ≤
      score A x + score B y + score C z := by
  have hd := spans A B C hp hn
  have ha := support A x hp.1 hp.2.1 (fun t ht => (hs t ht).1) (fun s => (hd s).1)
  have hb := support B y hp.1 hp.2.1 (fun t ht => (hs t ht).2.1) (fun s => (hd s).2.1)
  have hc := support C z hp.1 hp.2.1 (fun t ht => (hs t ht).2.2) (fun s => (hd s).2.2)
  exact ⟨ha,hb,hc,inequality A B C hp hn x y z hx hy hz hs ha hb hc⟩

#print axioms support
#print axioms entropy_floor
#print axioms volumes

end
end GrowthVolumeLaw
