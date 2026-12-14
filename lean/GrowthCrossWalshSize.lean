import GrowthCrossWalshUndo

/-! At the exact nine-fourths count, all the displayed fixed-wire
conditional laws can coexist with the unconditional tests and even
all coefficient equations involving a matching wire. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nontrivial G]
local notation "n" => (Fintype.card (Side G) : ℝ)
local notation "T" => ListIndex G
local notation "Ix" => Side G
local notation "s" => (shift (G:=G))
local notation "M" => Matrix (Side G) (Side G) ℂ
local notation "A" => (fstLeg (J:=G))
local notation "B" => (sndLeg s)
local notation "C" => (trdLeg s)

theorem barrier (k : ℕ) (hk : Fintype.card G = 2^k) :
    ∃ D : M, Frame D ∧ Fintype.card T ^ 4 = Fintype.card Ix ^ 9 ∧
      Function.Injective (fun t : T => (A D t,B D t,C D t)) ∧
      (∑ t : T, growth (A D t) (B D t) (C D t)) = n^3 ∧
      (∀ t : T, 0 < growth (A D t) (B D t) (C D t) ∧
        n^3 * prob t = growth (A D t) (B D t) (C D t)) ∧
      Witness (A D) (B D) (C D) prob (log (n^3)) ∧
      (∀ (σ : Type) [DecidableEq σ] (P : T → σ) (B0 : σ → ℝ),
        Response (A D) (B D) (C D) P B0 → ∀ u,
        n^3 * ∑ t ∈ univ.filter (fun t => P t = u), prob t ≤ B0 u) ∧
      (∀ i j l a b c, i = a ∨ j = b ∨ l = c →
        table s D (i,j,l) (a,b,c) = (1 : Matrix (Ix × Ix × Ix) (Ix × Ix × Ix) ℂ) (i,j,l) (a,b,c)) ∧
      (∃ q, GrowthConditional.Single (A D) (B D) (C D) q ∧ GrowthRecord.mass q = prob) ∧
      (∃ q, GrowthConditional.Pair (A D) (B D) (C D) q ∧ GrowthRecord.mass q = prob) ∧
      (¬∃ q, GrowthConditional.Pair (fun t => undo D (A D t)) (fun t => undo D (B D t))
        (fun t => undo D (C D t)) q) ∧
      (∑ t : T, term (A D t) (B D t) (C D t)) ≠ 1 := by
  have hn : Fintype.card Ix = 2^(4*k) := by
    simp only [Side,Fintype.card_prod,hk,show 4*k=k*4 by omega,pow_mul]
    ring
  obtain ⟨D,hD⟩ := frame (ι:=Side G) (4*k) hn
  obtain ⟨p,hp⟩ := single s D hD
  obtain ⟨q,hq⟩ := pair s D hD
  have hm : Fintype.card G < Fintype.card Ix := by
    have hg := Fintype.one_lt_card (α:=G)
    simp only [Side,Fintype.card_prod]
    exact lt_mul_of_one_lt_right (by omega) (one_lt_mul_of_lt_of_le hg
      (one_lt_mul_of_lt_of_le hg hg.le).le)
  refine ⟨D,hD,(GrowthLatin.barrier (G:=G)).1,
    distinct s D hD (fun i j he => congrArg Prod.fst he),total s D hD,?_,
    test s D hD,fun _ _ => group s D hD,matched s D hD,
    ⟨p,hp,uniform s D hD hp.1⟩,⟨q,hq,uniform s D hD hq.1⟩,?_,failure s D hD hm⟩
  · intro t
    refine ⟨?_,cap s D hD t⟩
    rw [price s D hD]
    positivity
  obtain ⟨ha,hb,hc⟩ := undo_all s D hD
  rw [ha,hb,hc]
  exact GrowthLatin.rejection

#print axioms barrier
end
end GrowthCross.Walsh
