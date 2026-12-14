import SmithUltra

/-! Any gauge over the ultralimit field lifts to a globally bounded
sequence of gauges with bounded inverses. Repair the representative off
an ultrafilter-large set by replacing the whole matrix with the identity. -/
namespace SmithGauge.Ultra
open Filter Topology Matrix
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

def applyGauge (φ : R →+* S) : Gauge R m →* Gauge S m :=
  Units.map φ.mapMatrix.toMonoidHom

theorem eval_ext {x y : Seq v} (h : ∀ n, atN v n x = atN v n y) : x = y :=
  Subtype.ext (funext h)

theorem matrix_ext {A B : Matrix (Fin m) (Fin m) (Seq v)}
    (h : ∀ n, (atN v n).mapMatrix A = (atN v n).mapMatrix B) : A = B := by
  apply Matrix.ext
  intro i j
  exact eval_ext v fun n => congrArg (fun M => M i j) (h n)

theorem repair (A : Matrix (Fin m) (Fin m) (Seq v)) (h : 0 < val v A.det) :
    ∃ B : Matrix (Fin m) (Fin m) (Seq v),
      IsUnit B ∧ (proj v).mapMatrix B = (proj v).mapMatrix A := by
  obtain ⟨a,ha,hl⟩ := exists_between h
  let good (n : ℕ) := a < v (atN v n A.det)
  have he : ∀ᶠ n in U, good n := (tends v A.det).eventually (lt_mem_nhds hl)
  classical
  let X (n : ℕ) := if good n then (atN v n).mapMatrix A else 1
  have hb (i j : Fin m) : ∃ b : ℝ≥0, ∀ n, v (X n i j) ≤ b := by
    obtain ⟨b,hb⟩ := (A i j).property
    refine ⟨max b 1,fun n => ?_⟩
    unfold X
    split
    · exact (hb n).trans (le_max_left _ _)
    · rw [Matrix.one_apply]
      split
      · rw [map_one]; exact le_max_right _ _
      · rw [map_zero]; exact zero_le
  let B := Matrix.of fun i j => (⟨fun n => X n i j,hb i j⟩ : Seq v)
  have hx (n : ℕ) : (atN v n).mapMatrix B = X n := rfl
  refine ⟨B,(Matrix.isUnit_iff_isUnit_det _).mpr ?_,?_⟩
  · apply invertible v (lt_min ha zero_lt_one)
    intro n
    rw [RingHom.map_det,hx]
    unfold X
    split
    · rw [← RingHom.map_det]
      exact (min_le_left _ _).trans (le_of_lt (by assumption : good n))
    · rw [det_one,map_one]
      exact min_le_right _ _
  · ext i j
    apply proj_eq
    filter_upwards [he] with n hn
    exact congrArg (fun M => M i j) ((hx n).trans (ite_eq_left hn))

theorem gauge_surjective : Function.Surjective (applyGauge (m := m) (proj v)) := by
  intro G
  choose f hf using fun i j => Ideal.Quotient.mk_surjective (G.val i j)
  let A := Matrix.of f
  have hA : (proj v).mapMatrix A = G.val := Matrix.ext hf
  have hp : 0 < val v A.det := by
    rw [← norm_proj v,RingHom.map_det,hA]
    exact (norm v).pos_iff.mpr (det_ne_zero_of_left_inverse G.inv_val)
  obtain ⟨B,hb,he⟩ := repair v A hp
  exact ⟨hb.unit,Units.ext (he.trans hA)⟩

def BoundedGauge (G : ℕ → Gauge K m) : Prop :=
  (∀ i j, ∃ b : ℝ≥0, ∀ n, v ((G n).val i j) ≤ b) ∧
  (∀ i j, ∃ b : ℝ≥0, ∀ n, v ((G n).inv i j) ≤ b)

theorem assemble (G : ℕ → Gauge K m) (h : BoundedGauge v G) :
    ∃ A : Gauge (Seq v) m, ∀ n, applyGauge (atN v n) A = G n := by
  let A := Matrix.of fun i j => (⟨fun n => (G n).val i j,h.1 i j⟩ : Seq v)
  let B := Matrix.of fun i j => (⟨fun n => (G n).inv i j,h.2 i j⟩ : Seq v)
  have hab : A * B = 1 := by
    apply matrix_ext v
    intro n
    rw [map_mul,map_one]
    exact (G n).val_inv
  exact ⟨⟨A,B,hab,mul_eq_one_comm.mp hab⟩,fun n => Units.ext rfl⟩

#print axioms gauge_surjective
#print axioms assemble
end
end SmithGauge.Ultra
