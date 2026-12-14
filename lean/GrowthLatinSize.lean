import GrowthLatinGroup

/-! No duplicates or zero padding at the nine-fourths count. -/
namespace GrowthLatin
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nontrivial G]
abbrev Side (G : Type) := G × G × G × G
abbrev ListIndex (G : Type) := G × Side G × Side G
def shift (i : G) : Side G := (i,0,0,0)

local notation "n" => (Fintype.card (Side G) : ℝ)
local notation "T" => ListIndex G
local notation "a" => (fun t : ListIndex G => first t)
local notation "b" => (second (shift (G:=G)))
local notation "c" => (third (shift (G:=G)))

theorem barrier :
    Fintype.card T ^ 4 = Fintype.card (Side G) ^ 9 ∧
    Function.Injective (index (shift (G:=G))) ∧
    (∑ t : T, growth (a t) (b t) (c t)) = n^3 ∧
    Witness a b c prob (log (n^3)) ∧
    (∀ t : T, 0 < growth (a t) (b t) (c t) ∧ n^3 * prob t = growth (a t) (b t) (c t)) ∧
    (∀ (σ : Type) [DecidableEq σ] (P : T → σ) (B0 : σ → ℝ),
      Response a b c P B0 → ∀ k,
      n^3 * ∑ t ∈ univ.filter (fun t => P t = k), prob t ≤ B0 k) ∧
    (∑ t : T, term (a t) (b t) (c t)) ≠ 1 := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have hm : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp (t : T) : 0 < growth (a t) (b t) (c t) ∧
      n^3 * prob t = growth (a t) (b t) (c t) := by
    rw [price,prob]
    exact ⟨div_pos hn hm,by field_simp⟩
  refine ⟨?_,distinct _ (fun i j he => congrArg Prod.fst he),?_,test _,hp,fun _ _ => group _,?_⟩
  · simp only [ListIndex,Side,Fintype.card_prod]
    ring
  · simp_rw [← fun t => (hp t).2]
    rw [← Finset.mul_sum,mass,mul_one]
  obtain ⟨k,hk⟩ := exists_ne (0:G)
  exact missing _ (k := (0,k,0,0)) (fun j he => hk (congrArg (fun p => p.2.1) he).symm)

#print axioms barrier
end
end GrowthLatin
