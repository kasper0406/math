import GrowthMaskCount

/-! No additive structure is required for either partition. Distances
are computed up to one global phase for each pair of compared rows. -/
namespace GrowthMask
open Finset Matrix
noncomputable section

variable {H A P Q : Type} [Fintype A] [DecidableEq H]
    {a R T : ℝ} {X Y Z : A → Matrix H H ℂ}
    {t : H → H → H → P} {b : H → H → H → H → Q}

def Products (X Y : A → Matrix H H ℂ) (t : H → H → H → P) (R : ℝ) : Prop :=
  ∀ i j k l m o, t i j k = t l m o → ∃ c : ℂ, ‖c‖ = 1 ∧
    ∑ s, ‖X s i j * Y s j k - c * (X s l m * Y s m o)‖ ≤ R

/-- Compare X_ij / Y_hk with X_lm / Y_ho by multiplying through by
the common unit Y_hk Y_ho. -/
def Ratios (X Y : A → Matrix H H ℂ) (b : H → H → H → H → Q) (T : ℝ) : Prop :=
  ∀ h i j k l m o, b h i j k = b h l m o → ∃ c : ℂ, ‖c‖ = 1 ∧
    ∑ s, ‖X s i j * Y s h o - c * (X s l m * Y s h k)‖ ≤ T

/-- A required and a forbidden product must remain separated in distance
even after optimizing their relative phase. -/
theorem distinguish (hu : GrowthCircuit.Uniform a X Y Z)
    (i j k l m o h : H) (c : ℂ) (hc : ‖c‖ = 1)
    (he : ∑ s, ‖X s i j * Y s m o - c * (X s l h * Y s h k)‖ < a⁻¹) :
    i=l ∧ j=m ∧ k=o := by
  by_contra ht
  have hn := hu.game i m k l j o
  have ha := hu.1
  rw [ite_eq_right (fun p => ht ⟨p.1,p.2.1.symm,p.2.2⟩)] at hn
  have h0 := (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast ha.ne')
  have hm := hu.game l h k l h k
  rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at hm
  let f s := X s i j * (Y s m o * Z s k l)
  let g s := X s l h * (Y s h k * Z s k l)
  have heq : ‖∑ s, g s‖ = a⁻¹ := by
    have hh := congrArg norm hm
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,norm_one] at hh
    rw [← one_div,eq_div_iff ha.ne',mul_comm]
    exact hh
  have hh (s) : ‖f s - c * g s‖ = ‖X s i j * Y s m o - c * (X s l h * Y s h k)‖ := by
    have h1 : f s - c*g s = (X s i j * Y s m o - c * (X s l h * Y s h k))*Z s k l := by
      unfold f g
      ring
    rw [h1,norm_mul,hu.2.2.2.2.1,mul_one]
  have hq : ‖∑ s, (f s - c * g s)‖ < a⁻¹ :=
    lt_of_le_of_lt (norm_sum_le _ _) ((sum_congr rfl fun s _ => hh s).trans_lt he)
  change ∑ s, f s = 0 at h0
  rw [sum_sub_distrib,h0,zero_sub,norm_neg,← mul_sum,norm_mul,hc,one_mul,heq] at hq
  exact lt_irrefl _ hq

theorem Products.output (hp : Products X Y t R) (hu : GrowthCircuit.Uniform a X Y Z)
    (hr : R < a⁻¹) : Output t := by
  intro i j k l m o he
  obtain ⟨c,hc,hh⟩ := hp i j k l m o he
  have hb := distinguish hu i j o l j k m c hc (hh.trans_lt hr)
  exact ⟨hb.1,hb.2.2.symm⟩

theorem Products.unique (hp : Products X Y t R) (hq : Ratios X Y b T)
    (hu : GrowthCircuit.Uniform a X Y Z) (hr : R+T < a⁻¹) : Unique t b := by
  intro h i j k l m o ht hb
  obtain ⟨c,hc,hh⟩ := hp l m o l h o ht
  obtain ⟨d,hd,hv⟩ := hq h i j k l m o hb
  apply distinguish hu i j k l m o h (d*c) (by rw [norm_mul,hd,hc,mul_one])
  refine lt_of_le_of_lt ?_ hr
  refine le_trans ?_ (add_le_add hh hv)
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have he : (X s i j * Y s m o - d*c * (X s l h * Y s h k)) * Y s h o =
      (X s l m * Y s m o - c * (X s l h * Y s h o)) * (d*Y s h k) +
      (X s i j * Y s h o - d * (X s l m * Y s h k)) * Y s m o := by ring
  have ht' := (congrArg norm he).trans_le (norm_add_le _ _)
  rw [norm_mul,hu.2.2.2.1,mul_one,norm_mul,norm_mul d,hd,hu.2.2.2.1,
    mul_one,mul_one,norm_mul,hu.2.2.2.1,mul_one] at ht'
  exact ht'

/-- Product width times the largest anchored ratio width is at least n^5.
R and T are unnormalized within-class diameters over all seeds. -/
theorem widths [Fintype P] [Fintype Q] [Fintype H] (hu : GrowthCircuit.Uniform a X Y Z)
    (hp : Products X Y t R) (hq : Ratios X Y b T) (ht : 0 ≤ T) (hr : R+T < a⁻¹) :
    Fintype.card H ^ 5 ≤ Fintype.card Q * Fintype.card P :=
  (hp.unique hq hu hr).order (hp.output hu (lt_of_le_of_lt (le_add_of_nonneg_right ht) hr))

#print axioms distinguish
#print axioms Products.unique
#print axioms widths
end
end GrowthMask
