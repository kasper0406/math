import GrowthVolumeExtract

/-! Independent orthogonal projections lose at most the sum of their
codimensions in squared distance to the diagonal tensor. -/
namespace GrowthVolume
open Matrix GrowthFrame Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J : Type} [Fintype J] [DecidableEq J]
local notation "D" => diagVec J 𝕜
local notation "q" => (Fintype.card J : ℝ)
local notation "M" => Matrix J J 𝕜
variable (P Q H : Matrix J J 𝕜)

theorem identity : Orth (1 : M) := ⟨conjTranspose_one,Matrix.one_mul _⟩
theorem compl (hp : Orth P) : Orth (1-P) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,hp.1]
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hp.2,sub_self,sub_zero]

omit [DecidableEq J] in
theorem tensor_orth (hp : Orth P) (hq : Orth Q) (hh : Orth H) :
    Orth (P ⊗ₖ (Q ⊗ₖ H)) := by
  constructor
  · rw [conjTranspose_kronecker,conjTranspose_kronecker,hp.1,hq.1,hh.1]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,hp.2,hq.2,hh.2]

def score (P Q H : M) := RCLike.re (Dᴴ*((P ⊗ₖ (Q ⊗ₖ H))*D)).trace

theorem score_eq : score P Q H = ∑ i, ∑ j, RCLike.re (P i j * (Q i j * H i j)) := by
  simp only [score,diagVec,Matrix.trace,diag_apply,of_apply,Matrix.mul_apply,conjTranspose_apply,
    Fintype.sum_prod_type,kronecker_apply,ite_and,apply_ite star,star_zero,star_one,ite_mul,mul_ite,
    zero_mul,mul_zero,one_mul,mul_one,Fintype.sum_unique]
  simp only [← map_sum]
  simp [-map_sum]

theorem rotate : score P Q H = score Q H P := by
  rw [score_eq,score_eq]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  congr 1
  ring

theorem full : score P 1 1 = RCLike.re P.trace := by
  simp only [score_eq,Matrix.one_apply,Matrix.trace,diag_apply,← map_sum]
  simp

theorem subtract : score (1-P) Q H = score 1 Q H - score P Q H := by
  simp only [score_eq,Matrix.sub_apply,sub_mul,map_sub,sum_sub_distrib]

theorem mass_diag (hp : Orth P) (hq : Orth Q) (hh : Orth H) :
    score P Q H = ‖(P ⊗ₖ (Q ⊗ₖ H))*D‖^2 := by
  let T := P ⊗ₖ (Q ⊗ₖ H)
  have ht := tensor_orth P Q H hp hq hh
  have he := congrArg RCLike.re (rect_trace (T*D))
  rw [trace_mul_comm,conjTranspose_mul,ht.1,Matrix.mul_assoc,← Matrix.mul_assoc T,ht.2,
    RCLike.ofReal_re] at he
  exact he

theorem le (hp : Orth P) (hq : Orth Q) (hh : Orth H) : score P Q H ≤ score 1 Q H := by
  have hu := (mass_diag (1-P) Q H (compl _ hp) hq hh).symm.le
  rw [subtract] at hu
  exact sub_nonneg.mp ((sq_nonneg _).trans hu)

theorem loss (hp : Orth P) (hq : Orth Q) (hh : Orth H) :
    ‖D - (P ⊗ₖ (Q ⊗ₖ H))*D‖^2 ≤
      RCLike.re (1-P).trace + RCLike.re (1-Q).trace + RCLike.re (1-H).trace := by
  have h₀ : ‖D‖^2 = q := by
    have hu := mass_diag (1:M) 1 1 identity identity identity
    rw [full,trace_one,RCLike.natCast_re,one_kronecker_one,one_kronecker_one,Matrix.one_mul] at hu
    exact hu.symm
  have h₁ := le Q H (1-P) hq hh (compl _ hp)
  rw [← rotate (1-P),rotate 1 H,rotate H (1-P),subtract,subtract] at h₁
  have h₂ := le H (1-P) 1 hh (compl _ hp) identity
  rw [rotate H,rotate 1 (1-P),full,subtract] at h₂
  have h₃ := le H 1 (1-Q) hh identity (compl _ hq)
  rw [← rotate (1-Q),rotate 1 1,rotate 1 (1-Q),full,subtract] at h₃
  have he := tensor_orth P Q H hp hq hh
  rw [rect_diff,h₀,← mass_diag _ _ _ hp hq hh,trace_mul_comm,conjTranspose_mul,he.1,Matrix.mul_assoc]
  change q + score P Q H - 2*score P Q H ≤ _
  rw [rotate 1 Q H] at h₁
  rw [rotate 1 H 1,full] at h₃
  rw [trace_sub,trace_sub,trace_sub,map_sub,map_sub,map_sub,trace_one,RCLike.natCast_re]
  simp only [trace_sub,map_sub,trace_one,RCLike.natCast_re] at h₂ h₃
  linarith

#print axioms loss

end
end GrowthVolume
