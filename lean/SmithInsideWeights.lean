import SmithWidePolygon

/-! Conditional probabilities for isolating the two product summands.
Both convex combinations use the same total mixture weight a. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

def blendX (a b : ℝ) := (1-b-a)/(1-2*b)
def chanceX (a b : ℝ) := blendX a b * b / a
def chanceY (a b : ℝ) := (1-blendX a b) * b / (1-a)

variable {a b : ℝ}

theorem tilt (ha : 0 < a) (hu : a < 1-a) (hb : 0 ≤ b) (h : b ≤ a) :
    0 ≤ blendX a b ∧ blendX a b ≤ 1 ∧
    0 ≤ chanceX a b ∧ chanceX a b ≤ 1 ∧ 0 ≤ chanceY a b ∧ chanceY a b ≤ 1 ∧
    a = blendX a b * b + (1-blendX a b) * (1-b) ∧
    a * chanceX a b = blendX a b * b ∧
    (1-a) * chanceY a b = (1-blendX a b) * b := by
  have hd : 0 < 1-2*b := by linarith
  have he : 0 < 1-a := ha.trans hu
  have hp : 0 ≤ blendX a b := div_nonneg (by linarith) hd.le
  have hq : blendX a b ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hc : 0 ≤ 1-blendX a b := sub_nonneg.mpr hq
  refine ⟨hp,hq,div_nonneg (mul_nonneg hp hb) ha.le,(div_le_iff₀ ha).mpr ?_,
    div_nonneg (mul_nonneg hc hb) he.le,(div_le_iff₀ he).mpr ?_,?_,
    mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ he.ne'⟩
  · linarith only [mul_le_mul_of_nonneg_right hq hb,h]
  · linarith only [mul_nonneg hp hb,h,hu]
  have hdiv : blendX a b * (1-2*b) = 1-b-a := div_mul_cancel₀ _ hd.ne'
  linarith only [hdiv]

theorem chance_lower (ha : 0 < a) (hu : a < 1-a) (hb : 0 ≤ b) (h : b ≤ a) :
    b ≤ (1-a) * (chanceX a b + chanceY a b) := by
  obtain ⟨_,_,hx,_,_,_,_,ha',hb'⟩ := tilt ha hu hb h
  linarith only [ha',hb',mul_nonneg (sub_nonneg.mpr hu.le) hx]

def Budget (p : L → Law Bit) (o : L) :=
  1 ≤ ∑ j ∈ univ.erase o,
    (chanceX ((p o).w 0) ((p j).w 0) + chanceY ((p o).w 0) ((p j).w 0))

theorem enough (ha : 0 < (p o).w 0) (hu : (p o).w 0 < (p o).w 1)
    (hm : ∀ l, (p l).w 0 ≤ (p o).w 0) (hs : 1 ≤ ∑ l, (p l).w 0) : Budget p o := by
  have h0 : (p o).w 0 < 1 - (p o).w 0 := by linarith only [Wide.bit_total (p o),hu]
  apply le_of_mul_le_mul_left _ (ha.trans h0)
  rw [Finset.mul_sum,mul_one]
  rw [← add_sum_erase _ (fun l => (p l).w 0) (mem_univ o)] at hs
  exact le_trans (by linarith only [hs] : 1 - (p o).w 0 ≤ ∑ l ∈ univ.erase o,(p l).w 0)
    (sum_le_sum fun l _ => chance_lower ha h0 ((p l).nn 0) (hm l))

#print axioms tilt
#print axioms enough
end
end SmithMixed.Flag.Joint.Inside
