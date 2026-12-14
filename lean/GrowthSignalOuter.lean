import GrowthSignalOpenAI

/-! Composition with any outer multiplication formula. All copies using
one first coordinate are added before that coordinate is charged. -/
namespace GrowthSignal.OpenAI
open Matrix GrowthRoute.Direct GrowthFusion GrowthExact Finset
noncomputable section

variable {q b : ℕ} {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
local notation "n" => (Fintype.card I:ℝ)
local notation "H" => W q b

variable (z : U → Fin q → ℂ) (u γ : U → ℂ)
  (A B C : W q b → Matrix I I ℂ)

def mix (r : U) : Matrix I I ℂ :=
  ∑ j : W q b, (γ r * mode (z r) (u r) (fx j) (dx j)) • A j

def separates : Prop :=
  ∀ h j t : H, ∑ r, γ r * coeff (z r) (u r) h (j,t,t) = if j=h then 1 else 0

omit [Fintype I] in
theorem identity (hz : ∀ r l, ‖z r l‖ = 1) (hu : ∀ r, u r ≠ 0)
    (hs : separates (q:=q) (b:=b) z u γ)
    (ht : ∑ h, term (A h) (B h) (C h) = 1) (t : H) :
    resolves (mix z u γ A) B C (fun r h => left z u r h t * right z u r h t) 1 := by
  have hn (r l) : z r l ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he (h : H) (i j : I) :
      ∑ r, left z u r h t * right z u r h t * mix z u γ A r i j = A h i j := by
    simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [sum_comm]
    have hb (a : H) :
        ∑ r, left z u r h t * right z u r h t *
          (γ r * mode (z r) (u r) (fx a) (dx a) * A a i j) =
        (if a=h then 1 else 0) * A a i j := by
      rw [← hs h a t,Finset.sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [factor_coeff _ _ (hn r) (hu r)]
      unfold left right
      ring
    simp only [hb,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  unfold resolves
  rw [RCLike.ofReal_one,one_smul,← ht,sum_comm]
  refine sum_congr rfl fun h _ => ?_
  ext ⟨i,j,k⟩ ⟨l,m,o⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,← mul_assoc,
    ← Finset.sum_mul,he]

theorem outer (hz : ∀ r l, ‖z r l‖ = 1) (hu : ∀ r, u r ≠ 0)
    (hs : separates (q:=q) (b:=b) z u γ)
    (ht : ∑ h, term (A h) (B h) (C h) = 1) :
    ((b:ℝ)^q)^2*n^8 ≤ (literal (mix z u γ A) B C (left z u) (right z u))^2 *
      ((q:ℝ)*((b:ℝ)^2+2*b)+1) :=
  expanded z u (mix z u γ A) B C hz hu (identity z u γ A B C hz hu hs ht)

theorem circle (hz : ∀ r l, ‖z r l‖ = 1) (hu : ∀ r, ‖u r‖ = 1)
    (hs : separates (q:=q) (b:=b) z u γ)
    (ht : ∑ h, term (A h) (B h) (C h) = 1) :
    ((b:ℝ)^q)^2*n^8 ≤ (literal (mix z u γ A) B C (left z u) (right z u))^2 := by
  have hn (r) : u r ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have he := types (mix z u γ A) B C (left z u) (right z u)
    (fun _ (_ : Unit) => 1) (fun _ => 1) (fun _ => ())
    (fun t r h => by rw [pair_modulus _ _ hz hn,hu,_root_.one_zpow,mul_one])
    (identity z u γ A B C hz hn hs ht)
  simpa [GrowthRoute.Direct.W] using he

#print axioms identity
#print axioms outer
#print axioms circle
end
end GrowthSignal.OpenAI
