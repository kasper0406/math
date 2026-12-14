import SmithLiftScalar

/-! Polarization by finite differences. Only the final nonvanishing
argument will need the factorial to be invertible. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def signMask (K : Type) [Field K] (b : Fin n → Bool) : K :=
  ∏ i, if b i then 1 else -1

open scoped Classical in
theorem mask_cancel (K : Type) [Field K] (g : Fin n → Fin n) :
    ∑ b : Fin n → Bool, signMask K b * (if ∀ i, b (g i) then 1 else 0) =
      if Function.Surjective g then 1 else 0 := by
  classical
  let h (i : Fin n) (b : Bool) : K :=
    (if b then 1 else -1) * (if i ∈ Set.range g → b then 1 else 0)
  have he (b : Fin n → Bool) : (∀ i, b (g i) = true) ↔
      ∀ i, i ∈ Set.range g → b i = true :=
    ⟨fun hb _ ⟨i,hi⟩ => hi ▸ hb i, fun hb i => hb _ ⟨i,rfl⟩⟩
  have hh (i : Fin n) : ∑ b, h i b = if i ∈ Set.range g then 1 else 0 := by
    by_cases h' : i ∈ Set.range g <;> simp only [Fintype.sum_bool,h,h'] <;> simp
  trans ∏ i, ∑ b, h i b
  · rw [Fintype.prod_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [signMask,h,prod_mul_distrib,Fintype.prod_boole,he]
    split <;> simp_all only
  simp only [hh,Fintype.prod_boole]
  rfl

open scoped Classical in
theorem sum_surjective_perm (H : (Fin n → Fin n) → K) :
    ∑ g, (if Function.Surjective g then H g else 0) = ∑ σ : Slots n, H σ := by
  classical
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · exact fun σ _ => mem_filter.mpr ⟨mem_univ _,σ.surjective⟩
  · exact fun _ _ _ _ h => Equiv.ext (congrFun h)
  · intro g hg
    have hs := (mem_filter.mp hg).2
    exact ⟨Equiv.ofBijective g ⟨(Finite.injective_iff_surjective).mpr hs,hs⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

/-- On products of linear functions, finite differences retain exactly
the terms in which every slot appears once. -/
theorem mask_product (u : Fin n → Fin n → K) :
    ∑ b : Fin n → Bool, signMask K b *
      (∏ i, ∑ j, u i j * (if b j then 1 else 0)) =
      ∑ σ : Slots n, ∏ i, u i (σ i) := by
  classical
  simp only [Fintype.prod_sum,prod_mul_distrib,Fintype.prod_boole,mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_surjective_perm (fun g => ∏ i, u i (g i)))
  refine sum_congr rfl fun g _ => ?_
  have h := congrArg (fun x => (∏ i, u i (g i)) * x) (mask_cancel K g)
  rw [mul_sum,mul_ite,mul_one,mul_zero] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm]
  split <;> simp_all only

#print axioms mask_product
end
end SmithMixed.Flag.Joint.Highest
