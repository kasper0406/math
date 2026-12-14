import GrowthCrossWalshBlocks

/-! Any full multiplication block forces strict excess over the
diagonal price for a short list. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι × ι
local notation "T" => J × ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "L" => Matrix (ι × ι × ι) (ι × ι × ι) ℂ

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α × β ≃ ι)
local notation "P" => α × α × α
local notation "Q" => β × β × β

theorem block_strict (X Y Z : τ → M) (f : I → ℂ)
    (he : ∑ t, term (X t) (Y t) (Z t) = diagonal f)
    (p : P) (hp : ∀ q : Q, f (merge e p q) = 1)
    (hr : Fintype.card τ < Fintype.card β ^ 3) :
    ∑ i, ‖f i‖ < ∑ t, growth (X t) (Y t) (Z t) := by
  have hh (u : P) : ∑ q, ‖f (merge e u q)‖ ≤ charge e X Y Z u :=
    lower _ _ _ _ (block_terms e X Y Z f he u)
  have ht := block_terms e X Y Z f he p
  have hw : diagonal (fun q => f (merge e p q)) = (1:Matrix Q Q ℂ) := by
    ext a b
    rw [diagonal_apply,hp,Matrix.one_apply]
  rw [hw] at ht
  have hl : ∑ q, ‖f (merge e p q)‖ < charge e X Y Z p := by
    have hg := GrowthExact.strict _ _ _ ht hr
    simp only [hp,norm_one,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Nat.cast_mul]
    rw [show (Fintype.card β:ℝ) * (Fintype.card β * (Fintype.card β:ℝ)) =
      (Fintype.card β:ℝ)^3 by ring]
    exact hg
  rw [← Equiv.sum_comp (trial e) (fun i => ‖f i‖),Fintype.sum_prod_type]
  exact (sum_lt_sum (s:=univ) (fun i _ => hh i) ⟨p,mem_univ _,hl⟩).trans_le
    (block_price e X Y Z)

variable [AddCommGroup ι] (s : J → ι) (D : Matrix ι ι ℂ)

theorem repair_strict (hD : Frame D) (hs : Function.Injective s) (hm : m ≤ n)
    (X Y Z : τ → M) (he : ∑ t, term (X t) (Y t) (Z t) = gap D s)
    (p : P) (hp : ∀ q : Q, merge e p q ∉ occupied s)
    (hr : Fintype.card τ < Fintype.card β ^ 3) :
    2 * (n^3 - (Fintype.card T:ℝ)) < ∑ t, growth (X t) (Y t) (Z t) := by
  have hh := congrArg (turn D) he
  rw [turn_sum,turn_gap D s hD hs] at hh
  have ht := block_strict e (fun t => undo D (X t)) (fun t => undo D (Y t)) (fun t => undo D (Z t))
    (residual s) hh p (fun q => ite_eq_right (hp q)) hr
  rw [residual_mass s hs hm] at ht
  simpa only [growth,isometry D hD] using ht

#print axioms block_strict
#print axioms repair_strict
end
end GrowthCross.Walsh
