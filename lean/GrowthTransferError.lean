import GrowthTripleRobust
import GrowthTransfer

/-! The robust simultaneous dimension bounds for real or complex inputs. -/
namespace GrowthTransfer
open Finset Matrix GrowthFraction GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTriple

local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)

def error (A B C : τ → Matrix ι ι 𝕜) (p : D) : 𝕜 :=
  (if p.2.2.2 = p.1.1 ∧ p.2.2.1 = p.2.1.2 ∧ p.2.1.1 = p.1.2 then 1 else 0)
  - ∑ t, flat A t p.1 * (flat B t p.2.1 * flat C t p.2.2)

theorem approximate (A B C : τ → Matrix ι ι 𝕜) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∑ p, ‖error A B C p‖^2 ≤ n^3 * ε^2) :
    ∃ p : τ → ℝ, 1-ε ≤ (∑ t, p t) ∧ (∑ t, p t) ≤ 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ growth (A t) (B t) (C t)) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  obtain ⟨e,he⟩ := inclusion 𝕜
  let E (F : τ → Matrix ι ι 𝕜) := fun t => (F t).map e
  have hh (p : D) : residual (E A) (E B) (E C) p = e (error A B C p) := by
    simp only [GrowthTriple.residual,raw,error,map_sub,map_sum,map_mul,apply_ite e,map_one,map_zero,
      flat,E,Matrix.map_apply]
  have hs : ∑ p, ‖residual (E A) (E B) (E C) p‖^2 ≤ n^3 * ε^2 := by
    simp only [hh,he]; exact herr
  obtain ⟨p,hp,hq,hc,hd⟩ := robust _ _ _ hn hε hs
  refine ⟨p,hp,hq,fun t => ?_, fun s => ⟨(hd s).1.trans (span e (flat A) s),
    (hd s).2.1.trans (span e (flat B) s),(hd s).2.2.trans (span e (flat C) s)⟩⟩
  simpa only [growth,E,frob e he] using hc t

#print axioms approximate

end
end GrowthTransfer
