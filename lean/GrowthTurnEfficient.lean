import GrowthTurnExcess
import GrowthEfficient

/-! A rank-one directional price bound controls the entire overlap
sum after balancing the two sides of the one-wire transpose. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual GrowthRepair Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "Row" => Matrix Unit ι 𝕜

def test (u v : Row) : M := Matrix.of fun i j => star (u () i * v () j)

theorem test_norm (u v : Row) : ‖test u v‖ = ‖u‖*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique,test,Matrix.of_apply,
    norm_star,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

omit [DecidableEq ι] in
theorem test_mul (D : M) (u v : Row) :
    dotF (test u v) D = ∑ i, ∑ j, D i j * (u () i * v () j) := by
  simp [dot_sum,test]

variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

theorem rank_test (h : Efficient b ε A B C) (u v : Row) :
    (∑ t, weights A B C t * ‖dotF (test u v) (unitFactor (A t))‖^2) ≤
      2 * ((Fintype.card ι : ℝ) * (1+b) + ε) * (‖u‖^2 * ‖v‖^2) := by
  by_cases hu : u = 0
  · simp [hu,test_mul]
  by_cases hv : v = 0
  · simp [hv,test_mul]
  let r := ‖u‖*‖v‖
  have hr : 0 < r := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  let D := (r : 𝕜)⁻¹ • test u v
  have hd : ‖D‖ = 1 := by
    rw [show D = _ from rfl,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_pos hr,test_norm]
    exact inv_mul_cancel₀ hr.ne'
  let u' := (r : 𝕜)⁻¹ • u
  have he (i j : ι) : star (D i j) = ∑ _ : Unit, u' () i * v () j := by
    simp [D,test,u',RCLike.star_def,mul_assoc]
  have hn : ‖u'‖ * ‖v‖ = 1 := by
    unfold u'
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos hr,mul_assoc]
    exact inv_mul_cancel₀ hr.ne'
  have hh := directional A B C h D hd (fun _ : Unit => u') (fun _ => v) he
  simp only [Fintype.sum_unique,hn,Fintype.card_unit,Nat.cast_one,mul_one] at hh
  have ht (Z : M) : ‖dotF (test u v) Z‖ = ‖dotF D Z‖ * r := by
    unfold D
    rw [dotF,dotF,conjTranspose_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,
      norm_star,norm_inv,RCLike.norm_ofReal,abs_of_pos hr]
    field_simp
  have hx := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
  simp only [Finset.sum_mul,mul_assoc,ht,mul_pow,r] at hx ⊢
  exact hx

def row (L : M) (i : ι) : Row := Matrix.of fun _ j => L i j
def col (D : M) (j : ι) : Row := Matrix.of fun _ i => D i j

omit [DecidableEq ι] in
theorem dot_entry (L D Z : M) (i j : ι) :
    dotF (test (row L i) (col D j)) Z = (L*Z*D) i j := by
  simp only [test_mul,row,col,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mixed (h : Efficient b ε A B C) (L D : M) :
    ∑ t, weights A B C t * ‖L * unitFactor (A t) * D‖^2 ≤
      2 * ((Fintype.card ι : ℝ) * (1+b) + ε) * (‖L‖^2 * ‖D‖^2) := by
  have hu : ∑ i, ‖row L i‖^2 = ‖L‖^2 := by
    simp only [GrowthAlignment.rowSquare,row,Matrix.of_apply,Fintype.sum_unique]
  have hv : ∑ j, ‖col D j‖^2 = ‖D‖^2 := by
    simp only [GrowthAlignment.rowSquare,col,Matrix.of_apply,Fintype.sum_unique]
    rw [sum_comm]
  have he := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => rank_test A B C h (row L i) (col D j)))
  simp only [dot_entry,← Finset.mul_sum,← Finset.sum_mul,hu,hv] at he
  refine le_trans (le_of_eq ?_) he
  simp only [GrowthAlignment.rowSquare,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def balanceB (X Y Z : M) : M :=
  ((‖Z‖ / Real.sqrt (growth X Y Z) : ℝ) : 𝕜) • Y
def balanceC (X Y Z : M) : M :=
  (Real.sqrt (growth X Y Z) : 𝕜) • unitFactor Z

theorem balance_cost (X Y Z : M) :
    ‖balanceB X Y Z‖^2 * ‖X‖^2 = growth X Y Z := by
  have he : ‖balanceB X Y Z‖ * ‖X‖ =
      growth X Y Z / Real.sqrt (growth X Y Z) := by
    rw [balanceB,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (by positivity)]
    unfold growth
    ring
  have hg : 0 ≤ growth X Y Z := by unfold growth; positivity
  rw [← mul_pow,he,div_pow,Real.sq_sqrt hg]
  rcases hg.eq_or_lt with h|h
  · rw [← h]; norm_num
  · field_simp

theorem balance_term (X Y Z : M) :
    term X (balanceB X Y Z) (balanceC X Y Z) = term X Y Z := by
  by_cases hx : X=0
  · ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply,hx]
  by_cases hy : Y=0
  · ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply,hy,balanceB]
  by_cases hz : Z=0
  · ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply,hz,balanceC,unitFactor]
  have hg : 0 < growth X Y Z := by
    unfold growth; exact mul_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
      (norm_pos_iff.mpr hz)
  have hc : (‖Z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hp : (Real.sqrt (growth X Y Z) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hg).ne'
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [term_apply,balanceB,balanceC,Matrix.smul_apply,unitFactor,smul_eq_mul,
    RCLike.ofReal_div]
  field_simp

theorem mixed_balanced (h : Efficient b ε A B C) :
    ∑ s, ∑ t, ‖balanceB (A t) (B t) (C t) * balanceC (A s) (B s) (C s) * A t‖^2 ≤
      2 * ((Fintype.card ι : ℝ) * (1+b) + ε) * ∑ t, weights A B C t := by
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hh := mixed C A B (rotate _ _ _ (rotate _ _ _ h))
    (balanceB (A t) (B t) (C t)) (A t)
  rw [balance_cost] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun s _ => ?_
  rw [balanceC,Matrix.mul_smul,Matrix.smul_mul,norm_smul,RCLike.norm_ofReal,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by unfold growth; positivity)]
  unfold weights growth
  ring

/-- A price-efficient formula pays a rank surplus on each leg unless
its growth is already high. The variable S is the clipped trace of
the balanced formula and its third power is bounded by Γ²R. -/
theorem efficient_surplus (h : Efficient b ε A B C) :
    let N := (Fintype.card ι : ℝ)^3
    let m := ((∑ t, (A t).rank : ℕ) : ℝ)
    let Γ := ∑ t, weights A B C t
    ∃ S : ℝ, 0 ≤ S ∧ S^3 ≤ Γ^2 * Fintype.card τ ∧
      4 * (N-S) * (m-S) ≤
        (m-N) * (2 * ((Fintype.card ι : ℝ) * (1+b) + ε) * Γ - N) := by
  intro N m Γ
  let Y := fun t => balanceB (A t) (B t) (C t)
  let Z := fun t => balanceC (A t) (B t) (C t)
  have ht (t : τ) : term (A t) (Y t) (Z t) = term (A t) (B t) (C t) := balance_term _ _ _
  have hw (t : τ) : weights A Y Z t = weights A B C t := by
    unfold weights growth
    rw [← GrowthCut.term_norm,ht,GrowthCut.term_norm]
  have he : ∑ t, term (A t) (Y t) (Z t) = 1 := by simp only [ht,h.1]
  have hn : N ≤ m := by unfold N m; exact_mod_cast count A B C h.1
  have hc := score_bound A Y Z
  simp only [hw] at hc
  refine ⟨_,sum_nonneg fun _ _ => sum_nonneg fun _ _ => score_nonneg _ _ _ _,hc,?_⟩
  exact (surplus A Y Z he).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mixed_balanced A B C h) N) (sub_nonneg.mpr hn))

#print axioms mixed
#print axioms efficient_surplus
end
end GrowthTurn
