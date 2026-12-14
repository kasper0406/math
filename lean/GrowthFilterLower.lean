import GrowthFilterSpectral
import GrowthTripleExact

/-! Pair the filtered tensor with the original multiplication tensor
in the basis of right singular vectors. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact GrowthJoint.Fejer Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N : Matrix (ι × ι) (ι × ι) ℂ)
  (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)

omit [DecidableEq ι] in
theorem baseline (μ : D → ℝ) (hm : Balanced μ n) (hn : ∀ i, 0 ≤ μ i)
    (a b c : I → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hc : ∑ i, c i = 0) :
    n^3 ≤ ∑ p, μ p * exp (charge a b c p) := by
  have he := marginals μ hm (-a) (-b) (-c) 1
  simp only [Fintype.card_prod,Nat.cast_mul,sum_neg_distrib,ha,hb,hc,charge,Pi.neg_apply] at he
  rw [show n^3 = _ from (by ring : n^3 = n*n*n*1 - n*((-(0:ℝ)) + (-0) + (-0))),← he]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hn p)
  unfold charge
  linarith only [add_one_le_exp (a p.1 + b p.2.1 + c p.2.2)]

def cost (t : τ) : ℝ := ‖L*column (flat A t)‖ * ‖M*column (flat B t)‖ * ‖N*column (flat C t)‖

include hL hM hN hid in
theorem lower : n^3 ≤ ∑ t, cost A B C L M N t := by
  obtain ⟨X,a,hX,ha,hx⟩ := spectral L hL
  obtain ⟨Y,b,hY,hb,hy⟩ := spectral M hM
  obtain ⟨Z,c,hZ,hc,hz⟩ := spectral N hN
  let T := target X Y Z
  let x (t) (i : I) := (exp (a i):ℂ) * (X *ᵥ flat A t) i
  let y (t) (i : I) := (exp (b i):ℂ) * (Y *ᵥ flat B t) i
  let z (t) (i : I) := (exp (c i):ℂ) * (Z *ᵥ flat C t) i
  let r (t) (p : D) := star (T p) * (x t p.1 * y t p.2.1 * z t p.2.2)
  have he (p : D) : ∑ t, r t p = (↑(‖T p‖^2 * exp (charge a b c p)):ℂ) := by
    calc
      _ = star (T p) * (exp (charge a b c p) : ℂ) *
          ∑ t, (X *ᵥ flat A t) p.1 * (Y *ᵥ flat B t) p.2.1 * (Z *ᵥ flat C t) p.2.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        simp only [r,x,y,z,charge,exp_add,Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [rotated _ _ _ _ _ _ hid,Complex.ofReal_mul]
        change star (T p) * _ * T p = _
        rw [mul_right_comm,star_comm_self,RCLike.star_def,RCLike.mul_conj]
        rw [Complex.ofReal_pow]
        rfl
  have hf (t) : Complex.re (∑ p, r t p) ≤ cost A B C L M N t := by
    rw [cost,hx,hy,hz]
    exact (Complex.re_le_norm _).trans (dual X Y Z hX hY hZ (x t) (y t) (z t))
  have hs := sum_le_sum (s:=univ) (fun t _ => hf t)
  rw [← Complex.re_sum,sum_comm] at hs
  simp only [he,Complex.re_sum,Complex.ofReal_re] at hs
  exact (baseline _ (balanced X Y Z hX hY hZ) (fun _ => sq_nonneg _) a b c ha hb hc).trans hs

#print axioms lower

end
end GrowthFilter
