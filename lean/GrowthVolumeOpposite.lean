import GrowthVolumeDiag

/-! A large subfamily and its complement must give opposite approximate
diagonal tensors through the very same three controlled maps. -/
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

variable [Fintype τ] (hid : ∑ t, term (A t) (B t) (C t) = 1)

include hid in
theorem total_size :
    ‖∑ t, column (A t) (B t) (C t)‖^2 = n^3 := by
  let T := ∑ t, column (A t) (B t) (C t)
  have he := congrArg RCLike.re (rect_trace T)
  rw [trace_mul_comm,RCLike.ofReal_re] at he
  rw [← he]
  unfold T
  rw [Matrix.mul_sum,trace_sum]
  simp only [col_trace A B C hid,← trace_sum,hid,trace_one]
  rw [RCLike.natCast_re,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  ring

def block (S : Finset τ) := ∑ t ∈ S, column (A t) (B t) (C t)

theorem two_errors {I : Type} [Fintype I] (x y : Matrix I Unit 𝕜) :
    ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  linarith only [hh,sq_nonneg (‖x‖-‖y‖)]

variable [DecidableEq τ]

include hid in
theorem opposite {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (hs : d*r < n*(n^2-3*m)) :
    ∃ S : Finset τ, S.card = m+1 ∧ ∃ X Y Z : W,
      Bound a X ∧ Bound a Y ∧ Bound a Z ∧
      let F := (X ⊗ₖ (Y ⊗ₖ Z))
      ‖F * block A B C S - (d:𝕜) • diagVec L 𝕜‖^2 ≤ 3*d^2*q/a ∧
      ‖F * block A B C Sᶜ + (d:𝕜) • diagVec L 𝕜‖^2 ≤ 2*a^3*n^3 + 6*d^2*q/a := by
  obtain ⟨f,hf,X,Y,Z,hx,hy,hz,hD⟩ := isolate A B C hid hd hs
  obtain ⟨P,hp,ht,hu⟩ := clip_map X hx ha
  obtain ⟨Q,hq,hw,hv⟩ := clip_map Y hy ha
  obtain ⟨H,hh,hi,hb⟩ := clip_map Z hz ha
  let S := univ.image f
  let F := ((P*X) ⊗ₖ ((Q*Y) ⊗ₖ (H*Z)))
  let T := block A B C S
  let V := block A B C Sᶜ
  let D := (d:𝕜) • diagVec L 𝕜
  have he : T = ∑ i, column (A (f i)) (B (f i)) (C (f i)) := sum_image hf.injOn
  have hn : ‖F * T - D‖^2 ≤ 3*d^2*q/a := by
    have hu' := loss P Q H hp hq hh
    have hl := hu'.trans (add_le_add (add_le_add ht hw) hi)
    unfold F D
    rw [he,mul_kronecker_mul,mul_kronecker_mul,Matrix.mul_assoc,hD,
      Matrix.mul_smul,← smul_sub,norm_smul,RCLike.norm_ofReal,abs_of_pos hd,mul_pow,
      norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg d)).trans_eq (by ring)
  refine ⟨S,?_,_,_,_,hu,hv,hb,hn,?_⟩
  · rw [show S = univ.image f from rfl,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  change ‖F*V+D‖^2 ≤ _
  have hsum : T+V = ∑ t, column (A t) (B t) (C t) := sum_add_sum_compl _ _
  have htot := (hu.kron (hv.kron hb ha.le) ha.le).act (T+V)
  rw [hsum,total_size A B C hid] at htot
  change ‖F * _‖^2 ≤ _ at htot
  rw [show F*V+D = F*(∑ t, column (A t) (B t) (C t)) - (F*T-D) by
    rw [← hsum,Matrix.mul_add]; abel]
  apply (two_errors _ _).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left htot (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

#print axioms opposite

end
end GrowthVolume
