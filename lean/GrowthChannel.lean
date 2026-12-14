import GrowthSignalTail
import GrowthTripleProject

/-! Products of the last two factors may vary with the first label.
A column pays for the span of its contracted vectors. -/
namespace GrowthChannel
open Matrix GrowthAlignment GrowthSignal Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {U V J : Type} [Fintype U] [Fintype V] [Fintype J] [DecidableEq J]

variable (B : U → V → J → ℂ) (w : U → V → ℝ)

def width (v : V) := GrowthFraction.dim (fun u => B u v) univ

omit [Fintype V] in
theorem project :
    ∃ P : V → Matrix J J ℂ, (∀ v, ‖P v‖^2 = (width B v : ℝ)) ∧
      (∀ u v, P v *ᵥ B u v = B u v) := by
  choose P hP using fun v => GrowthTriple.projector (fun u => B u v) univ
  refine ⟨P, fun v => ?_, fun u v => (hP v).2.2.2.1 u (mem_univ _)⟩
  have ht := GrowthFrame.rect_trace (P v)
  rw [(hP v).1,(hP v).2.1] at ht
  have h := congrArg Complex.re ht
  rw [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at h
  exact h.symm.trans (hP v).2.2.1

def bridge : Matrix U (V × J) ℂ :=
  of fun u p => link (fun a b => B a b p.2) w u p.1

omit [DecidableEq J] in
theorem middle (hw : ∀ u v, 0 ≤ w u v)
    (hb : ∀ u v, ∑ i, ‖B u v i‖^2 ≤ w u v ^ 2) :
    ‖bridge B w‖^2 ≤ score w := by
  rw [rowSquare,score]
  refine sum_le_sum fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun v _ => ?_
  have hr : 0 ≤ GrowthSignal.row w u := sum_nonneg fun i _ => hw u i
  have hc : 0 ≤ GrowthSignal.col w v := sum_nonneg fun i _ => hw i v
  simp only [bridge,link,of_apply,norm_div,norm_mul,div_pow,mul_pow,RCLike.norm_ofReal,
    sq_abs,Real.sq_sqrt hr,Real.sq_sqrt hc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hb u v) (mul_nonneg hr hc)

def rightSide (P : V → Matrix J J ℂ) : Matrix (V × J) J ℂ :=
  of fun p j => (Real.sqrt (GrowthSignal.col w p.1) : ℂ) * P p.1 j p.2

theorem last (hw : ∀ u v, 0 ≤ w u v)
    (P : V → Matrix J J ℂ) (hP : ∀ v, ‖P v‖^2 = (width B v : ℝ)) :
    ‖rightSide w P‖^2 = ∑ v, GrowthSignal.col w v * (width B v : ℝ) := by
  rw [rowSquare,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  have hc : 0 ≤ GrowthSignal.col w v := sum_nonneg fun i _ => hw i v
  rw [← hP v,rowSquare,sum_comm]
  simp only [rightSide,of_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt hc,← Finset.mul_sum]

#print axioms project
#print axioms middle
#print axioms last
end
end GrowthChannel
