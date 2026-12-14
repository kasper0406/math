import GrowthFold

/-! Spectral truncation of the first frame and a two-term perturbation
estimate. No joint clipping or restriction on the other frames. -/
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

open GrowthSpectral
variable (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
local notation "D" => ((∑ t, g t) - n^3)

include hg ha hb hc hid in
theorem clip :
    ∃ P : U, Pᴴ=P ∧ P*P=P ∧ n^3-D ≤ n*RCLike.re P.trace ∧
      Cap (4*n) (P*X g A) := by
  let h := posSemidef_self_mul_conjTranspose (X g A)
  let Q := high h (4*n)
  have he := high_energy h (4*n)
  rw [projectedTrace _ (high_adj _ _) (high_idem _ _)] at he
  have hh := proj_dual A B C g hg ha hb hc hid Q (high_adj _ _) (high_idem _ _)
  have ht : n*RCLike.re Q.trace ≤ D := by
    change 4*n*RCLike.re Q.trace ≤ ‖Q*X g A‖^2 at he
    linarith only [he,hh,sq_nonneg ‖Q*Y g B C‖]
  refine ⟨low h (4*n),low_adj _ _,low_idem _ _,?_,?_⟩
  · change n^3-D ≤ n*RCLike.re (1-Q).trace
    rw [trace_sub,trace_one,map_sub,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul]
    linarith only [ht]
  · unfold Cap
    rw [conjTranspose_mul,low_adj,← Matrix.mul_assoc,Matrix.mul_assoc _ (X g A)]
    exact low_cap_one h _ (by positivity)

omit [Fintype τ] in
theorem bounded (h : ∀ t, ‖A t‖ ≤ 1) : Subunit (flat A) := by
  intro t
  have h' := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
  rw [rowSquare,one_pow] at h'
  rw [Fintype.sum_prod_type]
  exact h'

omit [DecidableEq ι] in
theorem change_second (P : U) (B' : τ → Matrix ι ι 𝕜) :
    P*pack A B C g - P*pack A B' C g =
      block g (P*flat A) (flat B-flat B') (flat C) := by
  unfold pack block
  rw [weighted_mul, Matrix.mul_assoc,← Matrix.mul_sub, ← Matrix.mul_sub,← Matrix.transpose_sub,
    ← weighted_sub]
  congr 3
  ext i t : 1
  simp [weighted,pair, sub_mul]

omit [DecidableEq ι] in
include hg in
theorem switch_last (P : U) (C' : τ → Matrix ι ι 𝕜) :
    ‖P*pack A B C g - P*pack A B C' g‖ = ‖P*pack A C B g - P*pack A C' B g‖ := by
  let e : (ι × ι) × (ι × ι) ≃ (ι × ι) × (ι × ι) := Equiv.prodComm _ _
  have he : P*pack A B C g - P*pack A B C' g =
      (P*pack A C B g - P*pack A C' B g).submatrix id e := by
    ext i ⟨j,k⟩ : 1
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,e,
      Equiv.prodComm_apply,pack,block_apply g hg,mul_comm (flat B j _)]
    rfl
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rowSquare,rowSquare]
  exact sum_congr rfl fun i _ => Equiv.sum_comp e (fun x =>
    ‖(P*pack A C B g - P*pack A C' B g) i x‖^2)

theorem one (hc' : ∀ t, ‖C t‖ ≤ 1) (P : U) (hp : Cap (4*n) (P*X g A)) (B' : τ → Matrix ι ι 𝕜)
    {d : ℝ} (hd : ‖X g B-X g B'‖^2 ≤ d) :
    ‖P*pack A B C g - P*pack A B' C g‖ ≤ Real.sqrt (4*n*d) := by
  rw [change_second]
  refine low_block (by positivity) ?_ ?_ (bounded C hc')
  · rw [weighted_mul]; exact hp
  · rw [weighted_sub]; exact hd

include hg hc in
theorem two (P : U) (hp : Cap (4*n) (P*X g A)) (B' C' : τ → Matrix ι ι 𝕜)
    (hb' : ∀ t, ‖B' t‖ ≤ 1) (he : ‖X g B-X g B'‖^2 ≤ 8*D)
    (hf : ‖X g C-X g C'‖^2 ≤ 2*D) :
    ‖P*pack A B C g - P*pack A B' C' g‖^2 ≤ 72*n*D := by
  have hu := one A B C g (fun t => (hc t).le) P hp B' he
  have hv := one A C B' g hb' P hp C' hf
  rw [← switch_last A B' C g hg P C'] at hv
  have h := (norm_sub_le_norm_sub_add_norm_sub (P*pack A B C g)
    (P*pack A B' C g) (P*pack A B' C' g)).trans (add_le_add hu hv)
  have hd : 0 ≤ D := by linarith only [hf,sq_nonneg ‖X g C-X g C'‖]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have h1 := Real.sq_sqrt (show 0 ≤ 4*n*(8*D) by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ 4*n*(2*D) by positivity)
  nlinarith only [h1,h2,sq_nonneg (Real.sqrt (4*n*(8*D))-2*Real.sqrt (4*n*(2*D)))]

#print axioms two
#print axioms clip
#print axioms change_second
#print axioms switch_last

end
end GrowthFold
