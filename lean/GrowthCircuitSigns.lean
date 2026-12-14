import GrowthCircuitTypes

/-! The finite signed correlation representation and its exact cost. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] {q : ℕ}

abbrev Seeds (q : ℕ) (A H : Type) := Word q A × Test q A H × Test q A H × Test q A H

def signCost (q : ℕ) (A H : Type) [Fintype H] [Fintype A] :=
  (q+1)^(Fintype.card A * (Fintype.card H)^2)

theorem seed_count (q : ℕ) :
    Fintype.card (Seeds q A H) = Fintype.card A ^ q * (2 * signCost q A H)^3 := by
  simp only [Seeds,Word,Test,Hist,Letter,signCost,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,sq]
  ring

def amp (a : ℝ) (F G K : A → Matrix H H ℂ) (s : Seeds q A H) :=
  (a:ℂ)^q * (phase F s.2.1 * (phase G s.2.2.1 * phase K s.2.2.2))

def bits (f : Word q A) (s : Test q A H) : Matrix (Word q H) (Word q H) ℝ :=
  Matrix.of fun i j => bit f s i j

theorem Uniform.signed_value {a : ℝ} {F G K : A → Matrix H H ℂ} (hu : Uniform a F G K)
    (i j k l m o : Word q H) :
    ∑ s : Seeds q A H, amp a F G K s *
      ((bit s.1 s.2.1 i m : ℂ) * ((bit s.1 s.2.2.1 j o : ℂ) * (bit s.1 s.2.2.2 k l : ℂ))) =
      if i = l ∧ j = m ∧ k = o then 1 else 0 := by
  rw [← hu.power,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← read_signs,← read_signs G,← read_signs K]
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  unfold amp
  dsimp only
  ring

theorem Uniform.weight {a : ℝ} {F G K : A → Matrix H H ℂ} (hu : Uniform a F G K)
    (q : ℕ) :
    ∑ s : Seeds q A H, |(amp a F G K s).re| ≤
      (Fintype.card A * a)^q * (signCost q A H : ℝ)^3 := by
  have he (s : Seeds q A H) : |(amp a F G K s).re| ≤ a^q/8 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [amp,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.1.le,
      phase_norm F hu.2.2.1,phase_norm G hu.2.2.2.1,phase_norm K hu.2.2.2.2.1]
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := univ) (fun s _ => he s)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,seed_count]
  push_cast
  exact le_of_eq (by ring)

def Signs (w : A → ℝ) (X Y Z : A → Matrix H H ℝ) : Prop :=
  (∀ t i j, |X t i j| = 1) ∧ (∀ t i j, |Y t i j| = 1) ∧ (∀ t i j, |Z t i j| = 1) ∧
  ∑ t, w t • term (X t) (Y t) (Z t) = 1

/-- All indices range over words of length q. At fixed base dimensions
and seed count the overhead polynomial in q is explicit. -/
theorem Uniform.signs {a : ℝ} {F G K : A → Matrix H H ℂ} (hu : Uniform a F G K)
    (q : ℕ) :
    ∃ (w : Seeds q A H → ℝ) (X Y Z : Seeds q A H → Matrix (Word q H) (Word q H) ℝ),
      Signs w X Y Z ∧ ∑ t, |w t| ≤ (Fintype.card A * a)^q * (signCost q A H : ℝ)^3 := by
  refine ⟨fun s => (amp a F G K s).re,fun s => bits s.1 s.2.1,
    fun s => bits s.1 s.2.2.1,fun s => bits s.1 s.2.2.2,
    ⟨fun _ _ _ => bit_abs _ _ _ _,fun _ _ _ => bit_abs _ _ _ _,fun _ _ _ => bit_abs _ _ _ _,?_⟩,
    hu.weight q⟩
  ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
  have hh := congrArg Complex.re (hu.signed_value i j k l m o)
  simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,apply_ite Complex.re,Complex.one_re,Complex.zero_re] at hh
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,bits,
    Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq] using hh

omit [DecidableEq A] in
theorem Signs.formula {w : A → ℝ} {X Y Z : A → Matrix H H ℝ} (hs : Signs w X Y Z) :
    (∑ t, term (w t • X t) (Y t) (Z t) = 1) ∧ price (fun t => w t • X t) Y Z =
      (Fintype.card H : ℝ)^3 * ∑ t, |w t| := by
  obtain ⟨hx,hy,hz,he⟩ := hs
  have hn (B : Matrix H H ℝ) (h : ∀ i j, |B i j| = 1) : ‖B‖ = Fintype.card H := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    rw [GrowthAlignment.rowSquare]
    simp [Real.norm_eq_abs,h,sq]
  constructor
  · rw [← he]
    refine sum_congr rfl fun t _ => ?_
    ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
    simp only [term_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  · rw [price,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_smul,hn _ (hx t),hn _ (hy t),hn _ (hz t),Real.norm_eq_abs]
    ring

#print axioms Uniform.signs
#print axioms Signs.formula
#print axioms seed_count
end
end GrowthCircuit
