import GrowthCrossWalshGroup

/-! Conditional laws exist for both families at once. Their label
marginals agree with the uniform global certificate by saturation. -/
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
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

open GrowthConditional

theorem single (hD : Frame D) : ∃ q, Single A B C q := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  refine GrowthConditional.lift _ _ _ _ _ _ (single_exact s D hD) (by positivity)
    (by rw [Fintype.card_prod,Nat.cast_mul]; ring) ?_ ?_
    (fun t => (totals A B C t).1) (fun t => (totals A B C t).2.1)
    (fun t i => (prices A B C t i (i,i)).1)
  · intro a
    unfold GrowthConditional.first growth rowLaw leftMass
    positivity
  intro a
  unfold GrowthConditional.last growth colLaw rightMass
  positivity

theorem pair (hD : Frame D) : ∃ q, Pair A B C q := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  refine GrowthConditional.lift _ _ _ _ _ _ (pair_exact s D hD) (by positivity)
    (by rw [Fintype.card_prod,Nat.cast_mul]; ring) ?_ ?_
    (fun t => (totals A B C t).2.2.1) (fun t => (totals A B C t).2.2.2)
    (fun t i => (prices A B C t i.1 i).2)
  · intro a
    unfold corners GrowthRecord.product growth rowLaw colLaw leftMass rightMass
    positivity
  intro a
  unfold edge growth
  positivity

theorem cap (hD : Frame D) (t : T) : n^3 * prob t = growth (A t) (B t) (C t) := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by exact_mod_cast Fintype.card_pos
  rw [price s D hD,prob]
  field_simp

theorem total (hD : Frame D) : ∑ t : T, growth (A t) (B t) (C t) = n^3 := by
  simp_rw [← cap s D hD]
  rw [← Finset.mul_sum,GrowthLatin.mass,mul_one]

theorem uniform (hD : Frame D) {Ω : Type} [Fintype Ω] {q u v : T × Ω → ℝ}
    (hq : GrowthRecord.Budget q u v (fun t => growth (A t) (B t) (C t)) (n^3)) :
    GrowthRecord.mass q = GrowthLatin.prob := by
  have hh (t) : GrowthRecord.mass q t ≤ prob t := by
    apply le_of_mul_le_mul_left _ hq.positive
    rw [cap s D hD]
    exact GrowthRecord.charges hq t
  ext t
  refine (hh t).eq_or_lt.resolve_right fun he => ?_
  have h := sum_lt_sum (s:=univ) (fun i _ => hh i) ⟨t,mem_univ _,he⟩
  rw [GrowthRecord.total q hq.total,GrowthLatin.mass] at h
  exact lt_irrefl _ h

theorem failure (hD : Frame D) (hm : Fintype.card J < Fintype.card ι) :
    (∑ t : T, term (A t) (B t) (C t)) ≠ 1 := by
  intro he
  have h1 : Fintype.card T < Fintype.card ι ^ 3 := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_succ',sq]
    exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
  have h2 := GrowthExact.strict A B C he h1
  exact (total s D hD).not_gt h2

#print axioms single
#print axioms pair
#print axioms cap
#print axioms total
#print axioms uniform
#print axioms failure
end
end GrowthCross.Walsh
