import SmithWeak

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable {S : Type} [Nonempty S] {E : Type} (r : E → ℕ)
    {B : S → Type} [∀ i, Field (B i)] (w : ∀ i, Valuation (B i) ℝ≥0)
    (φ : ∀ i, K →+* B i)

/-- The fields on the right can differ. The image of K must be dense
in their product for the given valuations. -/
def Approx : Prop := ∀ (x : ∀ i, B i) (ε : S → ℝ), (∀ i, 0 < ε i) →
    ∃ a : K, ∀ i, (w i (φ i a - x i) : ℝ) < ε i

theorem gauge {n : ℕ} (h : Approx w φ) (G : ∀ i, Gauge (B i) n) :
    ∃ H : Gauge K n, ∀ i, ∃ U : Gauge (w i).valuationSubring n,
      mapGauge (φ i) H = iso (w i) U * G i := by
  choose b hb using fun j k => h (fun i => (G i).val j k) (fun i => radius (w i) (G i))
    (fun i => positive (w i) (G i))
  let D := Matrix.of b
  choose U hu using fun i => near (w i) (G i) ((φ i).mapMatrix D) (fun j k => hb j k i)
  obtain ⟨i⟩ := ‹Nonempty S›
  have he : IsUnit D := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← map_ne_zero_iff _ (φ i).injective,
      RingHom.map_det,← hu]
    exact ((isUnit_iff_isUnit_det _).mp (iso (w i) (U i) * G i).isUnit).ne_zero
  obtain ⟨H,hH⟩ := he
  refine ⟨H,fun j => ⟨U j,Units.ext ?_⟩⟩
  change (φ j).mapMatrix H.val = _
  rw [hH,hu]

theorem moves (h : Approx w φ) (G : ∀ i, Moves (B i) r) :
    ∃ H : Moves K r, ∀ i, ∃ U : Moves (w i).valuationSubring r,
      mapMoves (φ i) r H = (fun e => iso (w i) (U e)) * G i := by
  choose H hH using fun e => gauge w φ h (fun i => G i e)
  refine ⟨H,fun i => ?_⟩
  choose U hU using fun e => hH e i
  exact ⟨U,funext hU⟩

#print axioms moves

end
end SmithGauge.Weak
