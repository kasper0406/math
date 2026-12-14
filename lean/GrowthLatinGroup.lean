import GrowthLatin

/-! Even the group constraints against all phase prices pass. -/
namespace GrowthLatin
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι)

def index (t : T) := (t.2,y s t.1 t.2,z s t.1 t.2)

omit [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] in
theorem distinct (hs : Function.Injective s) : Function.Injective (index s) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ he
  have ht : t = u := congrArg Prod.fst he
  subst u
  have hh : t.1+t.2+s j = t.1+t.2+s k := congrArg (fun p => p.2.1.2) he
  rw [hs (add_left_cancel hh)]

omit [Nonempty J] in
theorem matched (t : T) :
    ∑ p, GrowthTriple.atom first (second s) (third s) 1 1 1 t p = ((1/m:ℝ):ℂ) := by
  rw [sum_eq_single (index s t)]
  · have hh : target (1:U) 1 1 (index s t) = 1 := by
      change target (1:U) 1 1 (t.2,(t.2.2,t.2.1+t.2.2+s t.1),(t.2.1+t.2.2+s t.1,t.2.1)) = 1
      rw [GrowthTriple.single 1 t.2 t.2]
      simp
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    unfold index at hh
    simp [GrowthTriple.atom,hh,flat,first,second,third,GrowthFilter.unit,index]
    field_simp
  · rintro ⟨i,j,k⟩ _ h
    by_cases h1 : i=t.2
    · by_cases h2 : j=y s t.1 t.2
      · have h3 : k ≠ z s t.1 t.2 := fun h3 => h (by simp [index,h1,h2,h3])
        simp [GrowthTriple.atom,flat,second,third,GrowthFilter.unit,h3]
      simp [GrowthTriple.atom,flat,second,GrowthFilter.unit,h2]
    simp [GrowthTriple.atom,flat,first,GrowthFilter.unit,h1]
  · simp

theorem group {σ : Type} [DecidableEq σ] (P : T → σ) (B0 : σ → ℝ)
    (hr : Response first (second s) (third s) P B0) (k : σ) :
    n^3 * ∑ t ∈ univ.filter (fun t => P t = k), prob t ≤ B0 k := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by exact_mod_cast Fintype.card_pos
  have h1 : Orth (1:U) := by simp [Orth]
  have h := hr.2 1 1 1 h1 h1 h1 k (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => norm_one) (fun _ => norm_one) (fun _ => norm_one)
  simp only [mul_one] at h
  rw [sum_comm] at h
  simp only [matched,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/m)] at h
  apply le_trans _ ((le_div_iff₀ hn).mp h)
  simp only [prob,sum_const,nsmul_eq_mul]
  apply le_of_eq
  field_simp

omit [Nonempty J] in
theorem missing {k : ι} (hk : ∀ j,s j ≠ k) :
    ∑ t : T, term (first t) (second s t) (third s t) ≠ 1 := by
  intro he
  have hc := GrowthTriple.coefficient first (second s) (third s) he ((0,0),(0,k),(k,0))
  have hz (t : T) : flat first t (0,0) * (flat (second s) t (0,k) * flat (third s) t (k,0)) = 0 := by
    by_cases ht : (0,0) = t.2
    · simp [flat,second,GrowthFilter.unit,y,← ht,(hk t.1).symm]
    simp [flat,first,GrowthFilter.unit,ht]
  simp only [hz,sum_const_zero,raw,and_self,ite_true] at hc
  exact zero_ne_one hc

#print axioms distinct
#print axioms matched
#print axioms group
#print axioms missing
end
end GrowthLatin
