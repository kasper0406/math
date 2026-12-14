import GrowthSpillFamily
import GrowthSpillChoose

/-! Spectral clipping after removing prescribed coefficient spaces. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

theorem erase (A : τ → M) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (ha : ∀ t, ‖A t‖ ≤ 1) (J : Finset τ) {k : ℝ} (hk : 0 < k) :
    ∃ Q : U, Proj Q ∧ n^2 - (∑ t, d t)/k - J.card ≤ RCLike.re Q.trace ∧
       Cap k (Q * X d A) ∧ (∀ t ∈ J, applyP Q (A t) = 0) := by
  obtain ⟨P,hp,ht,hu⟩ := GrowthSpill.clip A d hd ha hk
  let L := of fun (x : ι × ι) (t : J) => A t.val x.1 x.2
  obtain ⟨Q,hq,hi,hqp,hf,htr⟩ := GrowthFront.remove P hp.2 L
  rw [Fintype.card_coe] at htr
  refine ⟨Q,⟨hq,hi⟩,by linarith,?_,?_⟩
  · have hs := GrowthFront.compl Q ⟨hq,hi⟩
    have hc := posSemidef_conjTranspose_mul_self (1-Q)
    rw [hs.1,hs.2] at hc
    have hh := (hu.mul_mul_conjTranspose_same Q).add
      (hc.smul (RCLike.ofReal_nonneg.mpr hk.le : 0 ≤ (k:𝕜)))
    unfold Cap
    convert hh using 1
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
      Matrix.smul_mul,← Matrix.mul_assoc,hqp,conjTranspose_mul,hq,hp.1,hi,smul_sub]
    have hPQ : P*Q=Q := by simpa only [conjTranspose_mul,hp.1,hq] using congrArg conjTranspose hqp
    simp only [Matrix.mul_assoc,hPQ]
    abel
  · intro t h
    ext i j
    exact congrArg (fun D => D (i,j) ⟨t,h⟩) hf

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (D : τ → Matrix ι ι 𝕜) (d : τ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (he : ∀ t, Small (d t) (C t - D t))

include hid hd he in
theorem deleted (J : Finset τ) (u : ℕ)
    (hm : ∀ t, u < (D t).rank → A t ∈ Submodule.span 𝕜 (A '' (J:Set τ)) ∨
      B t ∈ Submodule.span 𝕜 (B '' (J:Set τ)))
    (ha : ∀ t, ‖A t‖ ≤ 1) (hb : ∀ t, ‖B t‖ ≤ 1) {k : ℝ} (hk : 0 < k) :
    n^3 ≤ (∑ t, d t) + 2*n*((∑ t, d t)/k) + 2*n*J.card +
      (1+k)*((Fintype.card τ:ℝ)*u) := by
  obtain ⟨P,hp,ht,hu,hu'⟩ := GrowthSpill.erase A d hd ha J hk
  obtain ⟨Q,hq,hs,hv,hv'⟩ := GrowthSpill.erase B d hd hb J hk
  let F := total A B D P Q
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := image_proj F
  have hh : ProjW H := ⟨h₁,h₂⟩
  have hr : ‖H‖^2 ≤ (Fintype.card τ:ℝ)*u := by
    refine h₄.le.trans ?_
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    apply (rank_sum _ univ).trans
    rw [show (Fintype.card τ)*u = ∑ _t : τ, u by simp]
    apply sum_le_sum
    intro t _
    by_cases h : (D t).rank ≤ u
    · exact (piece_rank _ _ _).trans h
    rcases hm t (lt_of_not_ge h) with h | h
    · have h0 : col (0:M) = 0 := by ext; simp [col]
      rw [applyP_span P A J hu' h,piece,h0,Matrix.zero_mul,Matrix.zero_mul,rank_zero]
      exact Nat.zero_le _
    · have h0 : row (0:M) = 0 := by ext; simp [row]
      rw [applyP_span Q B J hv' h,piece,h0,Matrix.mul_zero,rank_zero]
      exact Nat.zero_le _
  have heq : H*(liftL P * liftR Q) = F + H*total A B (C-D) P Q := by
    rw [← entire A B C hid,split A B C D,Matrix.mul_add]
    exact congrArg (· + H*total A B (C-D) P Q) h₃
  have hi := trace_test _ _ _ (projL P hp) (projR Q hq) hh
  rw [heq,trace_add,map_add] at hi
  have ht' := test A B (C-D) d hd he P Q hu hv H h₂
  have ha' := mass A B (C-D) d hd he ha hb P Q hp hq
  have hb' := kept A B C hid P Q hp hq
  rw [split A B C D,trace_add,map_add] at hb'
  unfold F at hi
  have hn : 0 ≤ n := Nat.cast_nonneg _
  linarith only [hi,ht',ha',hb',mul_le_mul_of_nonneg_left ht hn,
    mul_le_mul_of_nonneg_left hs hn,mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+k by linarith)]

end
end GrowthSpill
