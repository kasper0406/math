import GrowthCrossWalshWitness

/-! Every product attains its whole phase price in the displayed
coordinates. This also handles arbitrary partitions of the labels. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι) (D : Matrix ι ι ℂ)
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

omit [Nonempty J] in
theorem cyclic (hD : Frame D) (t : T) (i j k : ι) :
    A t i j * B t j k * C t k i = N/W * N⁻¹ * N⁻¹ * N⁻¹ := by
  let l := t.2.1+t.2.2+s t.1
  simp only [fstLeg,sndLeg,trdLeg,cell,Matrix.smul_apply,smul_eq_mul,of_apply,y,z,
    Equiv.coe_fn_mk,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [← hD.level i t.2.1]
  have h1 := (hD.level j t.2.2).trans (hD.level i t.2.1).symm
  have h2 := (hD.level k l).trans (hD.level i t.2.1).symm
  unfold l at h2
  linear_combination
    N/W * (D i t.2.1)^2 * (D k (t.2.1+t.2.2+s t.1))^2 * h1 +
    N/W * (D i t.2.1)^4 * h2

omit [Nonempty J] in
theorem phase (hD : Frame D) (t : T) :
    ∑ p, GrowthTriple.atom A B C 1 1 1 t p = ((1/m:ℝ):ℂ) := by
  have he (p : I × I × I) : target (1:U) 1 1 p = raw p := by
    rw [← action]
    rw [sum_eq_single p]
    · simp [linear]
    · rintro ⟨i,j,k⟩ _ hp
      simp only [linear,Matrix.one_apply]
      split_ifs <;> simp
      grind
    simp
  have hn : N ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [atom,he,one_mulVec,raw,flat,Fintype.sum_prod_type,ite_and,apply_ite star,
    star_one,star_zero,ite_mul,zero_mul,one_mul,ite_div,zero_div,sum_ite_eq',mem_univ,
    ite_true,← ite_sum_zero]
  simp only [cyclic s D hD,sum_const,card_univ,nsmul_eq_mul,Complex.ofReal_one,
    Complex.ofReal_natCast,Complex.ofReal_div]
  field_simp

theorem group (hD : Frame D) {σ : Type} [DecidableEq σ] (P : T → σ) (B0 : σ → ℝ)
    (hr : Response A B C P B0) (k : σ) :
    n^3 * ∑ t ∈ univ.filter (fun t => P t = k), prob t ≤ B0 k := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by exact_mod_cast Fintype.card_pos
  have h1 : Orth (1:U) := by simp [Orth]
  have h := hr.2 1 1 1 h1 h1 h1 k (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => norm_one) (fun _ => norm_one) (fun _ => norm_one)
  simp only [mul_one] at h
  rw [sum_comm] at h
  simp only [phase s D hD,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/m)] at h
  apply le_trans _ ((le_div_iff₀ hn).mp h)
  simp only [prob,sum_const,nsmul_eq_mul]
  apply le_of_eq
  field_simp

#print axioms cyclic
#print axioms group
end
end GrowthCross.Walsh
