import GrowthDualExact
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Positive rescaling to an independent subfamily, preserving the
represented vector and weakly lowering any nonnegative linear cost.
Scalars are real even when the vectors have complex entries. -/

namespace GrowthPrune
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Orient a nontrivial dependence so that subtracting a small multiple
is cost-nonincreasing and decreases at least one coefficient. -/
theorem descent (s : Finset τ) (v : τ → V) (c : τ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hd : ¬ LinearIndepOn ℝ v (s : Set τ)) :
    ∃ g : τ → ℝ, (∑ i ∈ s, g i • v i) = 0 ∧ 0 ≤ ∑ i ∈ s, g i * c i ∧
      ∃ i ∈ s, 0 < g i := by
  obtain ⟨g,he,i,hi,hne⟩ := not_linearIndepOn_finset_iff.mp hd
  by_cases h : 0 ≤ ∑ i ∈ s, g i * c i ∧ ∃ i ∈ s, 0 < g i
  · exact ⟨g,he,h⟩
  have hn : ∀ j ∈ s, 0 ≤ g j → g j = 0 ∨ ∃ k ∈ s, 0 < g k := by
    intro j hj hg
    exact hg.eq_or_lt.imp Eq.symm fun hp => ⟨j,hj,hp⟩
  refine ⟨fun j => -g j, ?_, ?_, ?_⟩
  · simp only [neg_smul,sum_neg_distrib,he,neg_zero]
  · simp only [neg_mul,sum_neg_distrib,neg_nonneg]
    by_contra! hpos
    apply h
    refine ⟨hpos.le,?_⟩
    by_contra! hneg
    exact hpos.not_ge (sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (hneg j hj) (hc j))
  · simp only [neg_pos]
    by_contra! hpos
    exact h ⟨sum_nonneg fun j hj => mul_nonneg (hpos j hj) (hc j),
      (hn i hi (hpos i hi)).resolve_left hne⟩

/-- Move until the first nonnegative coefficient vanishes. -/
theorem boundary (s : Finset τ) (w g : τ → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hg : ∃ i ∈ s, 0 < g i) :
    ∃ a : ℝ, 0 < a ∧ (∀ i ∈ s, 0 ≤ w i - a*g i) ∧ ∃ i ∈ s, w i - a*g i = 0 := by
  classical
  obtain ⟨i,hi,hg⟩ := hg
  obtain ⟨j,hj,hmin⟩ := exists_min_image (s.filter fun k => 0 < g k)
    (fun k => w k / g k) ⟨i,mem_filter.mpr ⟨hi,hg⟩⟩
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have ha := div_pos (hw j hj) hj'
  refine ⟨w j / g j, ha, ?_, j,hj, by rw [div_mul_cancel₀ _ hj'.ne',sub_self]⟩
  intro k hk
  apply sub_nonneg.mpr
  rcases le_or_gt (g k) 0 with h | h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le h) (hw k hk).le
  · exact (le_div_iff₀ h).mp (hmin k (mem_filter.mpr ⟨hk,h⟩))

variable [Fintype τ]

/-- A cost-aware version of the conic Carathéodory reduction. -/
theorem vectors (v : τ → V) (c : τ → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ (s : Finset τ) (w : s → ℝ), (∀ i, 0 < w i) ∧
      (∑ i : s, w i • v i) = ∑ t, v t ∧
      (∑ i : s, w i * c i) ≤ ∑ t, c t ∧
      LinearIndependent ℝ (fun i : s => v i) := by
  classical
  let P (s : Finset τ) := ∃ w : τ → ℝ, (∀ i ∈ s, 0 < w i) ∧
    (∑ i ∈ s, w i • v i) = ∑ t, v t ∧ (∑ i ∈ s, w i * c i) ≤ ∑ t, c t
  have hu : P univ := ⟨fun _ => 1,by simp,by simp,by simp⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image (univ.filter P) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨w,hw,he,hc'⟩ := (mem_filter.mp hs).2
  refine ⟨s, fun i => w i, fun i => hw _ i.property, ?_, ?_, ?_⟩
  · rw [← s.sum_attach] at he
    exact he
  · rw [← s.sum_attach (fun i => w i * c i)] at hc'
    exact hc'
  change LinearIndepOn ℝ v (s : Set τ)
  by_contra hd
  obtain ⟨g,hg,hcost,hp⟩ := descent s v c hc hd
  obtain ⟨a,ha,hn,i,hi,hz⟩ := boundary s w g hw hp
  let u := fun j => w j - a*g j
  let t := s.filter fun j => 0 < u j
  have hts : t ⊆ s := filter_subset _ _
  have hlt : t ⊂ s := ⟨hts, fun h => (mem_filter.mp (h hi)).2.ne (Eq.symm hz)⟩
  have hz' (j : τ) (hj : j ∈ s) (hjt : j ∉ t) : u j = 0 :=
    (hn j hj).eq_or_lt.elim Eq.symm fun h => (hjt (mem_filter.mpr ⟨hj,h⟩)).elim
  apply (card_lt_card hlt).not_ge
  refine hmin t (mem_filter.mpr ⟨mem_univ _,u,fun j hj => (mem_filter.mp hj).2,?_,?_⟩)
  · rw [sum_subset hts (fun j hj hjt => by rw [hz' j hj hjt,zero_smul])]
    simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,hg,smul_zero,sub_zero,he]
  · rw [sum_subset hts (fun j hj hjt => by rw [hz' j hj hjt,zero_mul])]
    simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum]
    exact le_trans (sub_le_self _ (mul_nonneg ha.le hcost)) hc'

#print axioms vectors

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem term_real (A B C : Matrix ι ι 𝕜) (r : ℝ) :
    term (r • A) B C = r • term A B C := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [term_apply,Matrix.smul_apply,RCLike.real_smul_eq_coe_mul,mul_assoc]

theorem growth_real (A B C : Matrix ι ι 𝕜) (r : ℝ) (hr : 0 < r) :
    growth (r • A) B C = r * growth A B C := by
  rw [growth,growth,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  ring

theorem atom_real (A B C : Matrix ι ι 𝕜) :
    atom A B C = (growth A B C)⁻¹ • term A B C := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),RCLike.ofReal_inv]
  rfl

theorem atom_invariant (A B C : Matrix ι ι 𝕜) (r : ℝ) (hr : 0 < r) :
    atom (r • A) B C = atom A B C := by
  rw [atom_real,growth_real _ _ _ r hr,term_real,smul_smul,_root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one,atom_real]

variable (A B C : τ → Matrix ι ι 𝕜)

/-- Reduction for arbitrary real or complex exact formulas, including
ones with zero summands. The new normalized atoms are a subset of the
old ones. Independence is always over the reals. -/
theorem formula (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∃ (s : Finset τ) (X Y Z : s → Matrix ι ι 𝕜),
      Fintype.card s ≤ Fintype.card τ ∧
      (∑ i, term (X i) (Y i) (Z i)) = 1 ∧
      (∑ i, ‖X i‖ * ‖Y i‖ * ‖Z i‖) ≤ ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ ∧
      (∀ i, 0 < weights X Y Z i) ∧
      LinearIndependent ℝ (fun i => atom (X i) (Y i) (Z i)) ∧
      (∀ i : s, atom (X i) (Y i) (Z i) = atom (A i) (B i) (C i)) ∧
      LinearIndependent ℝ (fun i => term (X i) (Y i) (Z i)) := by
  obtain ⟨s,w,hw,he,hc,hi⟩ := vectors (fun t => term (A t) (B t) (C t))
    (weights A B C) (weights_nonneg A B C)
  let X := fun i : s => w i • A i
  let Y := fun i : s => B i
  let Z := fun i : s => C i
  have ht (i : s) : term (X i) (Y i) (Z i) = w i • term (A i) (B i) (C i) :=
    term_real _ _ _ _
  have hl : LinearIndependent ℝ (fun i => term (X i) (Y i) (Z i)) := by
    simp only [ht]
    exact hi.units_smul (fun i => Units.mk0 (w i) (hw i).ne')
  have hp (i : s) : 0 < weights X Y Z i := by
    rw [weights,growth,← GrowthCut.term_norm]
    exact norm_pos_iff.mpr (hl.ne_zero i)
  refine ⟨s,X,Y,Z,?_,?_,?_,hp,?_,fun i => atom_invariant _ _ _ _ (hw i),hl⟩
  · rw [Fintype.card_coe]
    exact card_le_univ _
  · simp only [ht, he, hid]
  · change (∑ i, growth (X i) (Y i) (Z i)) ≤ ∑ t, weights A B C t
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hc
    exact growth_real _ _ _ _ (hw i)
  · simp only [atom_real]
    exact hl.units_smul (fun i => Units.mk0 (weights X Y Z i)⁻¹ (inv_ne_zero (hp i).ne'))

#print axioms formula
end
end GrowthPrune
