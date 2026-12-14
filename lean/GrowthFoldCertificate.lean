import GrowthFoldTrace

/-! A rank-at-most-R approximation to an orthogonal projector of trace
at least n³-D. Its own trace is at least n³-5D. -/
namespace GrowthFold
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "V" => Matrix Unit ι 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
local notation "D" => ((∑ t, g t) - n^3)

include hg ha hb hc hid in
theorem certificate :
    ∃ F : W, F.rank ≤ Fintype.card τ ∧
      n^3-5*D ≤ RCLike.re F.trace ∧ ‖F‖^2 ≤ n^3+(72*n+8)*D := by
  choose r hr ht using fun t => common _ _ _ (ha t) (hb t) (hc t)
  let b := fun t => B t*((r t)ᴴ*r t)
  let c := fun t => (r t)ᴴ*r t*C t
  have hb' (t) : ‖b t‖ ≤ 1 := by
    refine (frobenius_norm_mul (B t) ((r t)ᴴ*r t)).trans ?_
    rw [hb,GrowthAligned.outerNorm _ _ (hr t) (hr t),one_mul]
  have he : ‖X g B-X g b‖^2 ≤ 8*D := by
    apply errorFrame B C A b g hg (cycleId A B C g hid) 8
    intro t
    rw [trace_mul_cycle']
    exact (ht t).2.1
  have hf : ‖X g C-X g c‖^2 ≤ 2*D := by
    apply errorFrame C A B c g hg (cycleId B C A g (cycleId A B C g hid)) 2
    intro t
    rw [trace_mul_cycle',trace_mul_cycle']
    exact (ht t).1
  obtain ⟨P,hp,hi,hl,hk⟩ := clip A B C g hg ha hb hc hid
  have hn := two A B C g hg hc P hk b c hb' he hf
  have hu := trace_error A B C g hg ha hid P hp hi b c (fun t => (ht t).2.2)
  let F := fold (P*pack A b c g)
  have heq : ‖F-(P ⊗ₖ (1 : M))‖^2 ≤ 72*n*D := by
    rw [norm_sub_rev]
    have h : fold (P*pack A B C g - P*pack A b c g) = P ⊗ₖ (1 : M)-F := by
      have hh : fold (P*pack A B C g - P*pack A b c g) =
          fold (P*pack A B C g)-F := rfl
      rw [hh,left,exact_fold _ _ _ _ hg hid,Matrix.mul_one]
    rw [← h,isometry]
    exact hn
  have hk' := residual_norm P hp hi (pack A b c g)
  change |n*RCLike.re P.trace-RCLike.re F.trace| ≤ 4*D at hu
  rw [hk'] at heq
  refine ⟨F,?_,by linarith only [hl,(abs_le.mp hu).2],?_⟩
  · apply rank A b c g hg P (fun t => (B t*(r t)ᴴ)ᴴ) r r (fun t => r t*C t)
    · intro t
      simp only [b,conjTranspose_conjTranspose,Matrix.mul_assoc]
    · intro t
      simp only [c,Matrix.mul_assoc]
  · change ‖F‖^2 + n*RCLike.re P.trace - 2*RCLike.re F.trace ≤ _ at heq
    linarith only [heq,(abs_le.mp hu).1,trace_bound P hp hi]

include hg hid in
theorem count (hn : 0 < n) : n^2 ≤ m := by
  have h := (Matrix.rank_mul_le_left (X g A) (Y g B C)ᴴ).trans (rank_le_card_width _)
  have hn' : 0 < Fintype.card ι := by exact_mod_cast hn
  rw [frame _ _ _ _ hg hid,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn'.ne')),
    Matrix.rank_one,Fintype.card_prod] at h
  rw [sq]
  exact_mod_cast h

#print axioms certificate
#print axioms count

end
end GrowthFold
