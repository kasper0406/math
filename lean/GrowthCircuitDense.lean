import GrowthCircuitReal

/-! A reduction from ordinary multiplication formulas to exact dense
phase correlations and back, at logarithmic cost and constant rank loss. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
local notation "n" => (Fintype.card H : ℝ)

theorem real_dense (X Y Z : A → Matrix H H ℝ) (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (k : ℕ) (hk : Fintype.card H = 2^k)
    (p : ℕ) (hp : 0 < p) (h : 2 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    ∃ (w : Eight A → ℝ) (F G K : Eight A → Matrix H H ℂ),
      Dense w F G K ∧ n^3 * (∑ s, w s) = (8*(p:ℝ))^3 * price X Y Z := by
  obtain ⟨D,hd⟩ := walsh k hk
  let L := 8 * (p:ℝ)
  obtain ⟨X',Y',Z',he,hx,hy,hz⟩ := flatten hd (by positivity) X Y Z hid p hp L
    (by unfold L; positivity) (threshold A H p h)
  obtain ⟨w,F,G,K,hdense,hw⟩ := GrowthCircuit.convert X' Y' Z'
    (fun t => L*n⁻¹ * ‖X t‖) (fun t => L*n⁻¹ * ‖Y t‖) (fun t => L*n⁻¹ * ‖Z t‖)
    hx hy hz (fun _ => by unfold L; positivity) he
  refine ⟨w,F,G,K,hdense,?_⟩
  have hn : n ≠ 0 := by rw [hk]; positivity
  rw [hw,price,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold L
  field_simp

abbrev Batch (A : Type) := Eight (Four A)

theorem batch_card (A : Type) [Fintype A] : Fintype.card (Batch A) = 32 * Fintype.card A := by
  simp [Batch,Eight,Four]; ring

theorem complex_dense (X Y Z : A → Matrix H H ℂ) (hid : ∑ t, term (X t) (Y t) (Z t) = 1)
    (k : ℕ) (hk : Fintype.card H = 2^k)
    (p : ℕ) (hp : 0 < p) (h : 8 * Fintype.card A * (Fintype.card H)^2 < 2^p) :
    ∃ (w : Batch A → ℝ) (F G K : Batch A → Matrix H H ℂ),
      Dense w F G K ∧ n^3 * (∑ s, w s) ≤ (8*(p:ℝ))^3 * (4 * price X Y Z) := by
  obtain ⟨B,C,D,he,hb⟩ := realify X Y Z hid
  have hh : 2 * Fintype.card (Four A) * (Fintype.card H)^2 < 2^p := by
    apply lt_of_eq_of_lt _ h
    simp only [Four,Fintype.card_prod,Fintype.card_bool]; ring
  obtain ⟨w,F,G,K,hd,hw⟩ := real_dense B C D he k hk p hp hh
  exact ⟨w,F,G,K,hd,hw.trans_le (mul_le_mul_of_nonneg_left hb (by positivity))⟩

theorem unit_norm (X : Matrix H H ℂ) (h : ∀ i j, ‖X i j‖ = 1) : ‖X‖ = n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [GrowthAlignment.rowSquare]; simp [h,sq]

theorem Dense.literal {w : A → ℝ} {F G K : A → Matrix H H ℂ} (hd : Dense w F G K) :
    (∑ s, term ((w s : ℂ) • F s) (G s) (K s) = 1) ∧
    price (fun s => (w s : ℂ) • F s) G K = n^3 * ∑ s, w s := by
  obtain ⟨hw,hf,hg,hk,he⟩ := hd
  constructor
  · rw [← he]
    refine sum_congr rfl fun t _ => ?_
    ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
    simp only [term_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  · rw [price,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_smul,unit_norm _ (hf t),unit_norm _ (hg t),unit_norm _ (hk t),
      Complex.norm_real,Real.norm_of_nonneg (hw t)]
    ring

#print axioms real_dense
#print axioms complex_dense
#print axioms Dense.literal
end
end GrowthCircuit
