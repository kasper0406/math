import GrowthCrossWalshWeight

/-! The inverse rotation reveals a diagonal residual. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι × ι
local notation "T" => J × ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "L" => Matrix (ι × ι × ι) (ι × ι × ι) ℂ
variable [AddCommGroup ι] (s : J → ι)

def link (t : T) : I := (t.2.1,t.2.2,t.2.1+t.2.2+s t.1)

omit [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] in
theorem links (hs : Function.Injective s) : Function.Injective (link s) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
  simp only [link,Prod.mk.injEq] at he ⊢
  obtain ⟨rfl,rfl,ht⟩ := he
  exact ⟨hs (add_left_cancel ht),rfl,rfl⟩

def occupied := (univ : Finset T).image (link s)
def residual (i : I) := if i ∈ occupied s then (1:ℂ)-((n/m:ℝ):ℂ) else 1

omit [Nonempty J] in
theorem raw (hs : Function.Injective s) :
    1 - (∑ t : T, term (GrowthLatin.first t) (GrowthLatin.second s t) (GrowthLatin.third s t)) =
      diagonal (residual s) := by
  ext i j
  have he (t : T) :
      term (GrowthLatin.first t) (GrowthLatin.second s t) (GrowthLatin.third s t) i j =
      if link s t = i then if i=j then ((n/m:ℝ):ℂ) else 0 else 0 :=
    tile (fun _ => ((n/m:ℝ):ℂ)) (link s t) i j
  rw [Matrix.sub_apply,Matrix.sum_apply,Matrix.one_apply,diagonal_apply]
  simp only [he]
  have h := Finset.sum_image (f:=fun k => if k=i then if i=j then ((n/m:ℝ):ℂ)
    else 0 else 0) (s:=univ) (links s hs).injOn
  rw [← h]
  change _ - (∑ k ∈ occupied s, _) = _
  rw [sum_ite_eq']
  unfold residual
  split_ifs <;> simp_all

theorem residual_mass (hs : Function.Injective s) (hm : m ≤ n) :
    ∑ i, ‖residual s i‖ = 2 * (n^3 - (Fintype.card T:ℝ)) := by
  have hp : 0 < m := by exact_mod_cast Fintype.card_pos
  have he (i) : ‖residual s i‖ = 1 + (if i ∈ occupied s then n/m-2 else 0) := by
    unfold residual
    split
    · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by rwa [one_mul])))]
      ring
    simp
  simp only [he,sum_add_distrib]
  rw [← sum_filter (p:=fun i => i ∈ occupied s),show univ.filter (fun i => i ∈ occupied s) = occupied s by ext; simp]
  simp only [sum_const,card_univ,nsmul_eq_mul,
    occupied,card_image_of_injective _ (links s hs),Fintype.card_prod,Nat.cast_mul]
  field_simp
  ring

#print axioms raw
#print axioms residual_mass
end
end GrowthCross.Walsh
