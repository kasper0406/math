import GrowthFilterRanks

/-! Full support and weighted Gram volume, including weights that vanish. -/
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

def gram : U := GrowthFrame.X w A * (GrowthFrame.X w A)ᴴ

def vol : ℝ := ‖(gram A w).det‖

theorem positive (S : Finset τ) (hs : ∀ t ∈ S, 0 < w t)
    (hd : dim (flat A) S = n^2) : 0 < vol A w := by
  let X := GrowthFrame.X w A
  have he : space (flat A) S ≤ Submodule.span ℂ (Set.range X.col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,ht,rfl⟩
    have hu : (√(w t) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hs t ht)).ne'
    have hh := Submodule.subset_span (R:=ℂ) (show X.col t ∈ Set.range X.col from ⟨t,rfl⟩)
    have h := Submodule.smul_mem (Submodule.span ℂ (Set.range X.col)) (√(w t) : ℂ)⁻¹ hh
    have hx : X.col t = (√(w t) : ℂ) • flat A t := by ext i; rfl
    rwa [hx,inv_smul_smul₀ hu] at h
  have hr : Fintype.card I ≤ (gram A w).rank := by
    rw [gram,rank_self_mul_conjTranspose,rank_eq_finrank_span_cols]
    refine le_trans ?_ (Submodule.finrank_mono he)
    unfold dim at hd
    rw [Fintype.card_prod]
    rw [sq] at hd
    exact_mod_cast hd.symm.le
  have hg : (gram A w).IsHermitian := (posSemidef_self_mul_conjTranspose X).isHermitian
  rw [hg.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hr
  have hh := eq_of_subset_of_card_le (subset_univ _) (show _ ≤ _ from
    (card_univ (α:=I)).le.trans hr)
  unfold vol
  rw [hg.det_eq_prod_eigenvalues]
  apply norm_pos_iff.mpr
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  have hi := (mem_filter.mp (hh.symm ▸ (mem_univ i))).2
  exact RCLike.ofReal_ne_zero.mpr hi

#print axioms positive

end
end GrowthVolumeLaw
