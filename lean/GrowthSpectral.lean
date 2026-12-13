import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-! Spectral truncation of a positive semidefinite covariance. Matrix
inequalities are stated as positive semidefiniteness of differences. -/
namespace GrowthSpectral
open Matrix Unitary
open scoped ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]

private def viaBasis (U : Matrix.unitaryGroup I 𝕜) (f : I → ℝ) : Matrix I I 𝕜 :=
  conjStarAlgAut 𝕜 _ U (diagonal (RCLike.ofReal ∘ f))

private theorem via_mul (U : Matrix.unitaryGroup I 𝕜) (f g : I → ℝ) :
    viaBasis U f * viaBasis U g = viaBasis U (fun i => f i * g i) := by
  unfold viaBasis
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_mul]

private theorem via_sub (U : Matrix.unitaryGroup I 𝕜) (f g : I → ℝ) :
    viaBasis U f - viaBasis U g = viaBasis U (fun i => f i - g i) := by
  unfold viaBasis
  rw [← map_sub, diagonal_sub]
  simp only [Function.comp_def, RCLike.ofReal_sub]

private theorem via_const (U : Matrix.unitaryGroup I 𝕜) (c : ℝ) :
    viaBasis U (fun _ => c) = (c : 𝕜) • (1 : Matrix I I 𝕜) := by
  unfold viaBasis
  have he : diagonal (RCLike.ofReal ∘ (fun _ : I => c)) =
      (c : 𝕜) • (1 : Matrix I I 𝕜) := by
    rw [← diagonal_one, ← diagonal_smul]
    simp only [Function.comp_def, Pi.smul_def, smul_eq_mul, mul_one]
  rw [he, map_smul, map_one]

private theorem via_psd (U : Matrix.unitaryGroup I 𝕜) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (viaBasis U f).PosSemidef := by
  have hd : (diagonal (RCLike.ofReal ∘ f) : Matrix I I 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i => RCLike.ofReal_nonneg.mpr (hf i)
  exact hd.mul_mul_conjTranspose_same (U : Matrix I I 𝕜)

variable {Z : Matrix I I 𝕜} (hZ : Z.PosSemidef) (c : ℝ)

/-- The spectral projection onto strict eigenvalues above the cutoff. -/
def high : Matrix I I 𝕜 :=
  viaBasis hZ.isHermitian.eigenvectorUnitary fun i =>
    if c < hZ.isHermitian.eigenvalues i then 1 else 0

/-- The nonnegative part of the shifted matrix, with eigenvalues
max(λ-c,0) in an orthonormal eigenbasis of Z. -/
def excess : Matrix I I 𝕜 :=
  viaBasis hZ.isHermitian.eigenvectorUnitary fun i =>
    max (hZ.isHermitian.eigenvalues i - c) 0

def low : Matrix I I 𝕜 := 1 - high hZ c

theorem high_adj : (high hZ c)ᴴ = high hZ c := by
  have h : (high hZ c).PosSemidef := by
    apply via_psd
    intro i
    split <;> simp
  exact h.isHermitian.eq

theorem high_idem : high hZ c * high hZ c = high hZ c := by
  unfold high
  rw [via_mul]
  congr 1
  funext i
  split <;> simp

theorem low_adj : (low hZ c)ᴴ = low hZ c := by
  rw [low, conjTranspose_sub, conjTranspose_one, high_adj]

theorem low_idem : low hZ c * low hZ c = low hZ c := by
  rw [low, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      high_idem, sub_self, sub_zero]

theorem excess_psd : (excess hZ c).PosSemidef :=
  via_psd _ _ fun _ => le_max_right _ _

theorem sub_excess_psd (hc : 0 ≤ c) : (Z - excess hZ c).PosSemidef := by
  unfold excess
  have hz : Z = viaBasis hZ.isHermitian.eigenvectorUnitary
      hZ.isHermitian.eigenvalues := hZ.isHermitian.spectral_theorem
  conv => arg 1; lhs; rw [hz]
  rw [via_sub]
  apply via_psd
  intro i
  exact sub_nonneg.mpr (max_le (sub_le_self _ hc) (hZ.eigenvalues_nonneg i))

theorem cap_psd : ((c : 𝕜) • (1 : Matrix I I 𝕜) + excess hZ c - Z).PosSemidef := by
  have he : (c : 𝕜) • (1 : Matrix I I 𝕜) + excess hZ c - Z =
      excess hZ c - (Z - (c : 𝕜) • (1 : Matrix I I 𝕜)) := by abel
  rw [he]
  have hz : Z = viaBasis hZ.isHermitian.eigenvectorUnitary
      hZ.isHermitian.eigenvalues := hZ.isHermitian.spectral_theorem
  conv => arg 1; rhs; lhs; rw [hz]
  rw [← via_const hZ.isHermitian.eigenvectorUnitary c, via_sub, excess, via_sub]
  exact via_psd _ _ fun _ => sub_nonneg.mpr (le_max_left _ _)

theorem excess_eq : excess hZ c = high hZ c * Z - (c : 𝕜) • high hZ c := by
  have hz : Z = viaBasis hZ.isHermitian.eigenvectorUnitary
      hZ.isHermitian.eigenvalues := hZ.isHermitian.spectral_theorem
  have hs : high hZ c * Z - (c : 𝕜) • high hZ c =
      high hZ c * (Z - (c : 𝕜) • (1 : Matrix I I 𝕜)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [hs]
  conv_rhs => rhs; lhs; rw [hz]
  rw [← via_const hZ.isHermitian.eigenvectorUnitary c, via_sub, high, via_mul, excess]
  congr 1
  funext i
  split
  · next hi => rw [one_mul, max_eq_left (sub_nonneg.mpr hi.le)]
  · next hi => rw [zero_mul, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]

theorem high_excess : high hZ c * excess hZ c = excess hZ c := by
  rw [excess_eq, Matrix.mul_sub, ← Matrix.mul_assoc, high_idem, Matrix.mul_smul, high_idem]

theorem low_excess : low hZ c * excess hZ c = 0 := by
  rw [low, Matrix.sub_mul, Matrix.one_mul, high_excess, sub_self]

/-- On the complementary projection the covariance is bounded by the cutoff. -/
theorem low_cap :
    ((c : 𝕜) • low hZ c - low hZ c * Z * low hZ c).PosSemidef := by
  have h := (cap_psd hZ c).mul_mul_conjTranspose_same (low hZ c)
  rwa [low_adj, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    low_excess, add_zero, Matrix.sub_mul, Matrix.smul_mul, low_idem] at h

theorem trace_excess : RCLike.re (excess hZ c).trace =
    RCLike.re (high hZ c * Z).trace - c * RCLike.re (high hZ c).trace := by
  rw [excess_eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, map_sub,
      RCLike.re_ofReal_mul]

theorem high_energy :
    c * RCLike.re (high hZ c).trace ≤ RCLike.re (high hZ c * Z).trace := by
  have h := (RCLike.nonneg_iff.mp (excess_psd hZ c).trace_nonneg).1
  rwa [trace_excess,sub_nonneg] at h

/-- A uniform upper bound for projected energy controls the trace
of the positive part, with no factor depending on dimension. -/
theorem trace_excess_le {d : ℝ} (h : ∀ P : Matrix I I 𝕜, Pᴴ=P → P*P=P →
    RCLike.re (P*Z).trace ≤ c * RCLike.re P.trace + d) :
    RCLike.re (excess hZ c).trace ≤ d := by
  rw [trace_excess]
  linarith only [h _ (high_adj hZ c) (high_idem hZ c)]

theorem high_psd : (high hZ c).PosSemidef := by
  apply via_psd
  intro i
  split <;> simp

theorem low_psd : (low hZ c).PosSemidef := by
  have he := Matrix.posSemidef_self_mul_conjTranspose (low hZ c)
  rwa [low_adj, low_idem] at he

theorem low_cap_one (hc : 0 ≤ c) :
    ((c : 𝕜) • (1 : Matrix I I 𝕜) - low hZ c * Z * low hZ c).PosSemidef := by
  have h := (high_psd hZ c).smul (RCLike.ofReal_nonneg.mpr hc : 0 ≤ (c : 𝕜))
  have e := h.add (low_cap hZ c)
  rw [← add_sub_assoc, ← smul_add, low, add_sub_cancel] at e
  exact e

include hZ
/-- A dimension-preserving factorization, so that a covariance can also
be used as a Gram sum indexed by its ambient space. -/
theorem psdFactor : ∃ U : Matrix I I 𝕜, Z = U * Uᴴ := by
  let f := fun i => Real.sqrt (hZ.isHermitian.eigenvalues i)
  let U := viaBasis hZ.isHermitian.eigenvectorUnitary f
  have hu : U.PosSemidef := via_psd _ _ fun _ => Real.sqrt_nonneg _
  refine ⟨U, ?_⟩
  rw [hu.isHermitian.eq]
  unfold U
  rw [via_mul]
  refine Eq.trans hZ.isHermitian.spectral_theorem ?_
  change viaBasis hZ.isHermitian.eigenvectorUnitary hZ.isHermitian.eigenvalues = _
  congr 1
  funext i
  exact (Real.mul_self_sqrt (hZ.eigenvalues_nonneg i)).symm

theorem trace_mul_psd {W : Matrix I I 𝕜} (hW : W.PosSemidef) :
    0 ≤ RCLike.re (Z * W).trace := by
  obtain ⟨U, hu⟩ := psdFactor hZ
  rw [hu, Matrix.mul_assoc, trace_mul_comm U]
  exact (RCLike.nonneg_iff.mp (hW.conjTranspose_mul_mul_same U).trace_nonneg).1

/-- In particular, this applies to any simultaneous compression of an
excess E and its dominating covariance W. No commutation is required. -/
theorem trace_square_le {W : Matrix I I 𝕜} (h : (W-Z).PosSemidef) :
    RCLike.re (Z * Z).trace ≤ RCLike.re (Z * W).trace := by
  have e := trace_mul_psd hZ h
  rwa [Matrix.mul_sub, trace_sub, map_sub, sub_nonneg] at e

theorem trace_compressed_excess_le (hc : 0 ≤ c) {J : Type*} [Fintype J] [DecidableEq J]
    (R : Matrix J I 𝕜) :
    let E := R * excess hZ c * Rᴴ
    RCLike.re (E * E).trace ≤ RCLike.re (E * (R * Z * Rᴴ)).trace := by
  intro E
  refine trace_square_le ((excess_psd hZ c).mul_mul_conjTranspose_same R) ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (sub_excess_psd hZ c hc).mul_mul_conjTranspose_same R

theorem high_trace_le : c * RCLike.re (high hZ c).trace ≤ RCLike.re Z.trace := by
  have h := trace_mul_psd (low_psd hZ c) hZ
  rw [low, Matrix.sub_mul, Matrix.one_mul, trace_sub, map_sub] at h
  exact (high_energy hZ c).trans (sub_nonneg.mp h)

theorem cutoff (k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : RCLike.re Z.trace ≤ c*k) :
    ∃ Q : Matrix I I 𝕜, Qᴴ = Q ∧ Q*Q = Q ∧ RCLike.re (1-Q).trace ≤ k ∧
      ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*Z*Q).PosSemidef := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    rw [zero_mul] at ht
    obtain ⟨hr,hi⟩ := RCLike.nonneg_iff.mp hZ.trace_nonneg
    have hz : Z = 0 := hZ.trace_eq_zero_iff.mp
      (RCLike.ext (by rw [RCLike.zero_re]; exact le_antisymm ht hr)
        (by rw [RCLike.zero_im]; exact hi))
    refine ⟨1, conjTranspose_one, Matrix.one_mul _, ?_, ?_⟩
    · simpa only [sub_self, Matrix.trace_zero, map_zero] using hk
    · rw [hz,RCLike.ofReal_zero,zero_smul,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
      exact PosSemidef.zero
  · refine ⟨low hZ c,low_adj hZ c,low_idem hZ c,?_,low_cap_one hZ c hc⟩
    rw [low,sub_sub_cancel]
    exact le_of_mul_le_mul_left ((high_trace_le hZ c).trans ht) hp

theorem splitCap {W : Matrix I I 𝕜} (hW : W.PosSemidef)
    (Q : Matrix I I 𝕜) (hq : Qᴴ = Q)
    (h : ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*(Z+W)*Q).PosSemidef) :
    ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*Z*Q).PosSemidef ∧
    ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*W*Q).PosSemidef := by
  rw [Matrix.mul_add, Matrix.add_mul] at h
  have hx := h.add (hW.mul_mul_conjTranspose_same Q)
  have hy := h.add (hZ.mul_mul_conjTranspose_same Q)
  rw [hq, ← sub_sub, sub_add_cancel] at hx
  rw [hq, add_comm (Q*Z*Q), ← sub_sub, sub_add_cancel] at hy
  exact ⟨hx,hy⟩

/-- A single projection works for two covariances on the same physical
space. Its codimension is at most k, including when c vanishes. -/
theorem simultaneous {W : Matrix I I 𝕜} (hW : W.PosSemidef)
    (k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (ht : RCLike.re Z.trace + RCLike.re W.trace ≤ c*k) :
    ∃ Q : Matrix I I 𝕜, Qᴴ = Q ∧ Q*Q = Q ∧ RCLike.re (1-Q).trace ≤ k ∧
      ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*Z*Q).PosSemidef ∧
      ((c : 𝕜) • (1 : Matrix I I 𝕜) - Q*W*Q).PosSemidef := by
  obtain ⟨Q,hq,hi,htr,h⟩ := cutoff (hZ.add hW) c k hc hk
    (by rwa [trace_add,map_add])
  exact ⟨Q,hq,hi,htr,splitCap hZ c hW Q hq h⟩

#print axioms excess_psd
#print axioms sub_excess_psd
#print axioms cap_psd
#print axioms low_cap
#print axioms low_cap_one
#print axioms high_energy
#print axioms trace_excess_le
#print axioms psdFactor
#print axioms trace_square_le
#print axioms trace_compressed_excess_le
#print axioms cutoff
#print axioms simultaneous
end
end GrowthSpectral
