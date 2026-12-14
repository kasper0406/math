import GrowthTriple
import GrowthTransfer

/-! The three simultaneous dimension bounds for real or complex inputs. -/
namespace GrowthTransfer
open Finset Matrix GrowthFraction GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTriple

theorem triple (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    ∃ p : τ → ℝ, (∑ t, p t) = 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ growth (A t) (B t) (C t)) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  obtain ⟨e,he⟩ := inclusion 𝕜
  obtain ⟨p,hp,hc,hd⟩ := certificate _ _ _ (exact_map e A B C hid) hn
  refine ⟨p,hp,fun t => ?_, fun s => ⟨(hd s).1.trans (span e (flat A) s),
    (hd s).2.1.trans (span e (flat B) s),(hd s).2.2.trans (span e (flat C) s)⟩⟩
  simpa only [growth,frob e he] using hc t

#print axioms triple

end
end GrowthTransfer
