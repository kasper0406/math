import GrowthCrossWalshFrame

/-! Rotated Latin lists. Their cyclic coefficient equations hold
whenever at least one pair of corresponding indices agrees. -/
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

def cell (p : I) := of fun i j => D i p.1 * D j p.2
def fstLeg (t : T) := ((n/m:ℝ):ℂ) • cell D t.2
def sndLeg (t : T) := cell D (y s t.1 t.2)
def trdLeg (t : T) := cell D (z s t.1 t.2)
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

def table (p q : ι × ι × ι) := (∑ t : T, term (A t) (B t) (C t)) p q

omit [Nonempty J] [DecidableEq ι] in
theorem entry (i j k a b c : ι) :
    table s D (i,j,k) (a,b,c) = ∑ t : T, (N/W) *
      ((D i t.2.1 * D a t.2.1) * (D j t.2.2 * D b t.2.2) *
        (D k (t.2.1+t.2.2+s t.1) * D c (t.2.1+t.2.2+s t.1))) := by
  rw [table,Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [term_apply,fstLeg,sndLeg,trdLeg,cell,Matrix.smul_apply,smul_eq_mul,of_apply,y,z,
    Equiv.coe_fn_mk,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

omit [AddCommGroup ι] in
theorem kernel (hD : Frame D) (i j a b : ι) :
    (∑ x : I, (D i x.1 * D a x.1) * (D j x.2 * D b x.2)) =
      (1 : U) (i,j) (a,b) := by
  have hh (p q) : ∑ r, D p r * D q r = (1:M) p q :=
    congrArg (fun X => X p q) hD.rows
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,hh,Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem block (p : J → I ≃ I) (hD : Frame D) (i j a b : ι) :
    (∑ t : T, N/W * (N⁻¹ * ((D i (p t.1 t.2).1 * D a (p t.1 t.2).1) *
      (D j (p t.1 t.2).2 * D b (p t.1 t.2).2)))) = (1 : U) (i,j) (a,b) := by
  let f (x : I) := (D i x.1 * D a x.1) * (D j x.2 * D b x.2)
  have he (k : J) : ∑ x, f (p k x) = (1 : U) (i,j) (a,b) :=
    (Equiv.sum_comp (p k) f).trans (kernel D hD i j a b)
  change ∑ t : T, N/W * (N⁻¹ * f (p t.1 t.2)) = _
  rw [← Finset.mul_sum,← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  have hn : N ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hm : W ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

#print axioms entry
#print axioms kernel
#print axioms block
end
end GrowthCross.Walsh
