import SmithProduct
import SmithFlagRepeatModel
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A Smith factorization whose input basis is adapted on reduction.
The row operations used to match two flags can be lifted while preserving
the entire endpoint norm, without a small-parameter argument. -/
namespace SmithGauge
open Matrix IsLocalRing Finset SmithMixed
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

abbrev Residue := ResidueField v.valuationSubring

def red : Gauge v.valuationSubring n →* Gauge (Residue v) n :=
  Units.map (residue v.valuationSubring).mapMatrix.toMonoidHom

theorem iso_det (U : Gauge v.valuationSubring n) :
    v (iso v U).val.det = 1 := by
  change v ((v.valuationSubring.subtype.mapMatrix U.val).det) = 1
  rw [← RingHom.map_det]
  exact (SmithReduction.residue_ne_zero_iff v _).mp ((residue_ne_zero_iff_isUnit _).mpr
    ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit))

/-- Integral entries and determinant of absolute value one suffice. -/
theorem integral_iso (G : Gauge K n) (hb : ∀ i j, v (G.val i j) ≤ 1)
    (hd : v G.val.det = 1) : ∃ U, iso v U = G := by
  let A : Matrix (Fin n) (Fin n) v.valuationSubring :=
    Matrix.of fun i j => ⟨G.val i j,hb i j⟩
  have he : v.valuationSubring.subtype.mapMatrix A = G.val := rfl
  have ha : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,SmithReduction.residue_ne_zero_iff]
    change v (v.valuationSubring.subtype A.det) = _
    rwa [RingHom.map_det,he]
  obtain ⟨U,hu⟩ := ha
  exact ⟨U,Units.ext (show v.valuationSubring.subtype.mapMatrix U.val = G.val by rw [hu,he])⟩

/-- Lift an invertible residue matrix while retaining all of its zero entries. -/
theorem lift_red (M : Matrix (Fin n) (Fin n) (Residue v)) (h : M.det ≠ 0) :
    ∃ U : Gauge v.valuationSubring n, (red v U).val = M ∧
      ∀ i j, U.val i j ≠ 0 → M i j ≠ 0 := by
  classical
  choose f hf using (fun y : Residue v => residue_surjective y)
  let A := Matrix.of fun i j => if M i j = 0 then 0 else f (M i j)
  have he : (residue v.valuationSubring).mapMatrix A = M := by
    ext i j
    change residue v.valuationSubring (A i j) = _
    by_cases hz : M i j = 0 <;> simp [A,hz,hf]
  have ha : IsUnit A := by
    rwa [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,he]
  obtain ⟨U,hu⟩ := ha
  refine ⟨U,show (residue v.valuationSubring).mapMatrix U.val = M by rw [hu,he],?_⟩
  rw [hu]
  intro i j hn hz
  exact hn (by simp [A,hz])

theorem permute_scale (a : Fin n → Kˣ) (σ : Equiv.Perm (Fin n))
    (U : Gauge v.valuationSubring n)
    (h : ∀ i j, U.val i j ≠ 0 → v (a (σ i) : K) ≤ v (a j : K)) :
    ∃ W, iso v W * scale a = scale (a ∘ σ) * iso v U := by
  let G := scale (a ∘ σ) * iso v U * (scale a)⁻¹
  have hb (i j : Fin n) : v (G.val i j) ≤ 1 := by
    change v ((diagonal (fun k => (a (σ k) : K)) * (iso v U).val * diagonal (fun k => (↑(a k)⁻¹ : K))) i j) ≤ 1
    rw [mul_diagonal,diagonal_mul]
    change v ((a (σ i) : K) * (U.val i j : K) * (↑(a j)⁻¹ : K)) ≤ 1
    by_cases hz : U.val i j = 0
    · simp [hz]
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_mul,← div_eq_mul_inv]
    exact (div_le_one (v.pos_iff.mpr (a j).ne_zero)).mpr
      ((mul_le_of_le_one_right zero_le (U.val i j).property).trans (h i j hz))
  have hd : v G.val.det = 1 := by
    unfold G
    rw [Units.val_mul,Units.val_mul,det_mul,det_mul,map_mul,map_mul,iso_det,mul_one]
    have he : (scale (a ∘ σ)).val.det = (scale a).val.det := by
      simp only [scale,det_diagonal,Function.comp_apply]
      exact Equiv.prod_comp σ (fun i => (a i : K))
    rw [he,← map_mul,← det_mul]
    simp
  obtain ⟨W,hw⟩ := integral_iso v G hb hd
  refine ⟨W,?_⟩
  rw [hw]
  simp [G]

/-- At an arbitrary gauge the input isometry can be chosen to respect
any given probability flag on reduction. Tied blocks remain unrestricted. -/
theorem factor_adapted (G : Gauge K n) (p : Price.Law (Fin n)) :
    ∃ (U V : Gauge v.valuationSubring n) (a : Fin n → Kˣ),
      G = iso v U * scale a * iso v V ∧ Adapted p (red v V).val := by
  have : Nonempty (Fin n) := by
    by_contra! h
    have e := p.total
    simp at e
  obtain ⟨U,V,a,rfl⟩ := factor v G
  let M := (red v V).val
  have hm : Adapted (SmithMixed.Rank.uniform (Fin n)) M :=
    ⟨det_ne_zero_of_left_inverse (red v V).inv_val,fun _ _ _ => le_rfl⟩
  obtain ⟨N,σ,_,hn,hdet,hf⟩ := Flag.split hm (fun i => -(v (a i : K) : ℝ))
    p.w (fun _ _ h => (lt_irrefl _ h).elim)
  have hN : N.det ≠ 0 := by rw [det_mul] at hdet; exact left_ne_zero_of_mul hdet
  obtain ⟨R,hr,hr'⟩ := lift_red v N hN
  obtain ⟨W,hw⟩ := permute_scale v a σ R (fun i j h =>
    NNReal.coe_le_coe.mp (neg_le_neg_iff.mp (hn i j (hr' i j h))))
  refine ⟨U * W⁻¹,R * V,a ∘ σ,?_,?_⟩
  · rw [map_mul,map_inv,map_mul,← mul_assoc _ (iso v R) (iso v V),
      mul_assoc _ (scale _) (iso v R),← hw]
    simp [← mul_assoc]
  · rw [map_mul,Units.val_mul,hr]
    exact ⟨hdet,hf⟩

end
end SmithGauge
