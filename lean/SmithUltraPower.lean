import SmithUltraGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Passage of arbitrary Smith presentations to the ultralimit.
The diagonal entries are bounded because they are entries of a product
of the original matrix with two integral inverse changes. -/
namespace SmithGauge.Ultra
open Filter Topology Matrix SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {m : ℕ}

abbrev Sq (R : Type) (m : ℕ) := Matrix (Fin m) (Fin m) R
abbrev IntMat (v : Valuation K ℝ≥0) (m : ℕ) := ℕ → Sq v.valuationSubring m

def pack (A : IntMat v m) : Sq (Seq v) m :=
  Matrix.of fun i j => ⟨fun n => (A n i j : K),1,fun n => (A n i j).property⟩

def reduce (A : IntMat v m) : Sq (norm v).valuationSubring m :=
  Matrix.of fun i j => ⟨proj v (pack v A i j),
    le_of_tendsto (tends v (pack v A i j)) (Eventually.of_forall fun n => (A n i j).property)⟩

theorem pack_at (A : IntMat v m) (n : ℕ) :
    (atN v n).mapMatrix (pack v A) = v.valuationSubring.subtype.mapMatrix (A n) := rfl

theorem pack_proj (A : IntMat v m) :
    (proj v).mapMatrix (pack v A) =
      (norm v).valuationSubring.subtype.mapMatrix (reduce v A) := rfl

theorem reduce_inv {A B : IntMat v m} (h : ∀ n, A n * B n = 1) :
    reduce v A * reduce v B = 1 := by
  have he : pack v A * pack v B = 1 := by
    apply matrix_ext v
    intro n
    rw [map_mul,pack_at,pack_at,← map_mul,h,map_one,map_one]
  have hq := congrArg (proj v).mapMatrix he
  rw [map_mul,pack_proj,pack_proj,← map_mul,map_one,← map_one (norm v).valuationSubring.subtype.mapMatrix] at hq
  exact Matrix.ext fun i j => Subtype.ext (congrArg (fun N => N i j) hq)

theorem presentations (M : Sq (Seq v) m) :
    ∃ d : Fin m → Seq v,
      (∀ n, Presents v ((atN v n).mapMatrix M) (atN v n ∘ d)) ∧
      Presents (norm v) ((proj v).mapMatrix M) (proj v ∘ d) := by
  choose D A B hA hB hE using fun n =>
    show ∃ (d : Fin m → K) (A B : Sq v.valuationSubring m),
      (∃ L, L * A = 1) ∧ (∃ H, B * H = 1) ∧
      (atN v n).mapMatrix M = v.valuationSubring.subtype.mapMatrix A *
        diagonal d * v.valuationSubring.subtype.mapMatrix B from
      exists_presentation v ((atN v n).mapMatrix M)
  choose L hL using hA
  choose H hH using hB
  let X := pack v L * M * pack v H
  let d := fun i => X i i
  have he (n : ℕ) : (atN v n).mapMatrix X = diagonal (D n) := by
    have hl := congrArg v.valuationSubring.subtype.mapMatrix (hL n)
    have hh := congrArg v.valuationSubring.subtype.mapMatrix (hH n)
    rw [map_mul,map_one] at hl hh
    unfold X
    rw [map_mul,map_mul,pack_at,pack_at,hE,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,
      Matrix.one_mul, Matrix.mul_assoc,hh,Matrix.mul_one]
  have hd (n : ℕ) : atN v n ∘ d = D n := by
    funext i
    exact (congrArg (fun N => N i i) (he n)).trans (diagonal_apply_eq _ _)
  have heq : M = pack v A * diagonal d * pack v B := by
    apply matrix_ext v
    intro n
    have hdiag : (atN v n).mapMatrix (diagonal d) = diagonal (D n) := by
      rw [← hd n]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [map_mul,map_mul,pack_at,pack_at,hdiag,hE]
  refine ⟨d,fun n => ?_,reduce v A,reduce v B,⟨reduce v L,reduce_inv v hL⟩,
    ⟨reduce v H,reduce_inv v hH⟩,?_⟩
  · rw [hd]
    exact ⟨A n,B n,⟨L n,hL n⟩,⟨H n,hH n⟩,hE n⟩
  · have hdiag : (proj v).mapMatrix (diagonal d) = diagonal (proj v ∘ d) := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [h]
    rw [heq,map_mul,map_mul,pack_proj,pack_proj,hdiag]
    rfl

theorem power_limit (M : Sq (Seq v) m) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n => power v p ((atN v n).mapMatrix M)) U
      (𝓝 (power (norm v) p ((proj v).mapMatrix M))) := by
  obtain ⟨d,h,h'⟩ := presentations v M
  simp only [fun n => power_presented v p _ _ (h n),power_presented _ p _ _ h',
    Function.comp_apply,norm_proj]
  exact tendsto_finsetSum _ fun i _ =>
    (NNReal.tendsto_coe.mpr (tends v (d i))).rpow_const (.inr hp)

theorem log_limit (M : Sq (Seq v) m) {p : ℝ} (hp : 0 < p) (h : (proj v).mapMatrix M ≠ 0) :
    Tendsto (fun n => logCost v p ((atN v n).mapMatrix M)) U
      (𝓝 (logCost (norm v) p ((proj v).mapMatrix M))) :=
  ((power_limit v M hp.le).log ((power_pos_iff _ _ hp _).mpr h).ne').div_const p

#print axioms presentations
#print axioms power_limit
#print axioms log_limit
end
end SmithGauge.Ultra
