import GrowthOrbitEnergy

/-! All three vectors of a product come from the same orthonormal basis.
The offset difference of any two legs distinguishes the shift labels. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)
variable [Field K] [DecidableEq K] {J : Type} [Fintype J] [Nonempty J]
    {v : K × K → K → ℂ}
local notation "D" => J × K × K
local notation "m" => (Fintype.card J:ℝ)

def family (v : K × K → K → ℂ) (X : J → K) (t : D) : K → ℂ :=
  v (t.2.1,X t.1 + t.2.2)

variable (X Y Z : J → K)
local notation "f" => family v

omit [DecidableEq K] [Nonempty J] in
theorem total (F : GrowthMub.Frame v) (u : K → ℂ) (hu : ∑ i, ‖u i‖^2 = 1) :
    (∑ t, transition u (f X t)) = m*n := by
  have hh (i : J) : ∑ q : K × K, transition u (f X (i,q)) = n := by
    refine (Equiv.sum_comp ((Equiv.refl K).prodCongr (Equiv.addLeft (X i)))
      (fun p => transition u (v p))).trans (F.total u hu)
  rw [Fintype.sum_prod_type]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]

omit [DecidableEq K] [Nonempty J] in
theorem second (F : GrowthMub.Frame v) (u : K → ℂ) (hu : ∑ i, ‖u i‖^2 = 1) :
    (∑ t, transition u (f X t)^2) ≤ 2*m := by
  have hh (i : J) : ∑ q : K × K, transition u (f X (i,q))^2 ≤ 2 := by
    refine (Equiv.sum_comp ((Equiv.refl K).prodCongr (Equiv.addLeft (X i)))
      (fun p => transition u (v p)^2)).trans_le (F.collision u hu)
  rw [Fintype.sum_prod_type]
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => hh i)

omit [DecidableEq K] [Nonempty J] [Fintype J] in
theorem separate (F : GrowthMub.Frame v)
    (hi : Function.Injective (fun j => Y j - Z j)) (t s : D) (hne : t ≠ s)
    (he : t.2.1 = s.2.1) :
    transition (f Y t) (f Y s) * transition (f Z t) (f Z s) = 0 := by
  by_cases h : Y t.1 + t.2.2 = Y s.1 + s.2.2
  · have hn : Z t.1 + t.2.2 ≠ Z s.1 + s.2.2 := by
      intro hh
      have h1 : t.1 = s.1 := hi (by linear_combination h - hh)
      rw [h1] at h
      exact hne (Prod.ext h1 (Prod.ext he (add_left_cancel h)))
    unfold family
    rw [he,F.ortho _ _ _ hn,mul_zero]
  unfold family
  rw [he,F.ortho _ _ _ h,zero_mul]

variable [DecidableEq J]

omit [Nonempty J] [Fintype J] in
theorem cross (F : GrowthMub.Frame v)
    (hi : Function.Injective (fun j => Y j - Z j)) (t s : D) :
    transition (f Y t) (f Y s) * transition (f Z t) (f Z s) ≤
      (if t=s then 1 else 0) + if t.2.1=s.2.1 then 0 else (1/n)^2 := by
  by_cases h : t=s
  · subst s
    unfold family
    simp only [ite_true, self _ (F.unit _)]
    norm_num
  rw [ite_eq_right h,zero_add]
  split
  · exact (separate Y Z F hi t s h ‹_›).le
  · rw [sq]
    exact mul_le_mul (F.coherence _ _ (fun h => ‹t.2.1 ≠ s.2.1› (Prod.mk.inj h |>.1)))
      (F.coherence _ _ (fun h => ‹t.2.1 ≠ s.2.1› (Prod.mk.inj h |>.1))) (nonneg _ _) (by positivity)

#print axioms second
#print axioms cross
end
end GrowthOrbit
