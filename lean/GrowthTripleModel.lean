import GrowthTripleExact

/-! Pair each transformed summand with the normalized multiplication
tensor. The resulting array has unit marginals and its phase response
is bounded by the coefficient cost divided by the matrix size. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def mass (p : D) : ℝ := ‖target X Y Z p‖^2 / n

def atom (t : τ) (p : D) : ℂ :=
  star (target X Y Z p) *
    ((X *ᵥ flat A t) p.1 * (Y *ᵥ flat B t) p.2.1 * (Z *ᵥ flat C t) p.2.2) / (n:ℂ)

theorem marginals (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) (hn : 0 < n) :
    Balanced (mass X Y Z) 1 := by
  obtain ⟨hl,hm,hr⟩ := balanced X Y Z hX hY hZ
  unfold GrowthJoint.Fejer.Balanced mass
  simp only [← sum_div,hl,hm,hr,div_self hn.ne',implies_true,and_self]

theorem exactness (hid : ∑ t, term (A t) (B t) (C t) = 1) (p : D) :
    ∑ t, atom A B C X Y Z t p = (mass X Y Z p : ℂ) := by
  unfold atom mass
  rw [← sum_div,← mul_sum,rotated _ _ _ _ _ _ hid,mul_comm (star _),Complex.star_def,Complex.mul_conj,
    Complex.ofReal_div,Complex.sq_norm]

omit [Fintype τ] in
theorem phase_norm (hX : Orth X) (t : τ) (x : I → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    Real.sqrt (∑ i, ‖(X *ᵥ flat A t) i * x i‖^2) = ‖A t‖ := by
  simp only [norm_mul,hx,mul_one]
  rw [hX.energy]
  simp only [flat,Fintype.sum_prod_type,← GrowthAlignment.rowSquare,Real.sqrt_sq (norm_nonneg _)]

omit [Fintype τ] in
theorem phase (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) (t : τ) :
    PhaseBound (atom A B C X Y Z t) (g t/n) := by
  intro x y z hx hy hz
  let f := fun (i : I) => (X *ᵥ flat A t) i * x i
  let j := fun (i : I) => (Y *ᵥ flat B t) i * y i
  let k := fun (i : I) => (Z *ᵥ flat C t) i * z i
  have he (p : D) :
      atom A B C X Y Z t p * (x p.1 * y p.2.1 * z p.2.2) =
      star (target X Y Z p) * (f p.1 * j p.2.1 * k p.2.2) / (n:ℂ) := by
    unfold atom f j k
    ring
  simp_rw [he]
  rw [← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ n)]
  have hh := dual X Y Z hX hY hZ f j k
  unfold f j k at hh
  rw [phase_norm A X hX t x hx,phase_norm B Y hY t y hy,phase_norm C Z hZ t z hz] at hh
  exact div_le_div_of_nonneg_right hh (by positivity)

omit [Fintype τ] [DecidableEq ι] in
theorem support (t : τ) (p : D) (h : atom A B C X Y Z t p ≠ 0) :
    (X *ᵥ flat A t) p.1 ≠ 0 ∧ (Y *ᵥ flat B t) p.2.1 ≠ 0 ∧ (Z *ᵥ flat C t) p.2.2 ≠ 0 := by
  refine ⟨fun hz => h ?_,fun hz => h ?_,fun hz => h ?_⟩ <;> simp [atom,hz]

theorem model (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n)
    (x y z a b d : τ → ℝ)
    (hx : Ready (dim (flat A)) x a) (hy : Ready (dim (flat B)) y b)
    (hz : Ready (dim (flat C)) z d) :
    Nonempty (Model I (fun t => g t/n) x y z a b d) := by
  obtain ⟨ha,hb,hc⟩ := full_all A B C hid hn
  have he : n^2 = (Fintype.card (ι × ι) : ℝ) := by rw [Fintype.card_prod,Nat.cast_mul,sq]
  obtain ⟨P,α,hP,ht,hα⟩ := adapted (flat A) x a hx (ha.trans he)
  obtain ⟨Q,β,hQ,hu,hβ⟩ := adapted (flat B) y b hy (hb.trans he)
  obtain ⟨R,γ,hR,hv,hγ⟩ := adapted (flat C) z d hz (hc.trans he)
  refine ⟨⟨mass P Q R,atom A B C P Q R,α,β,γ,fun p => by unfold mass; positivity,
    marginals P Q R hP hQ hR hn,exactness A B C P Q R hid,phase A B C P Q R hP hQ hR,
    ?_,ht,hu,hv⟩⟩
  intro t p h
  obtain ⟨h₁,h₂,h₃⟩ := support A B C P Q R t p h
  exact ⟨hα _ _ h₁,hβ _ _ h₂,hγ _ _ h₃⟩

#print axioms phase
#print axioms model
end
end GrowthTriple
