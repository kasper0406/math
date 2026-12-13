import GrowthExact
import GrowthSpectral

/-! Shrinking a single cyclic term. A finite sum solves the discrete
Lyapunov equation for a nilpotent matrix. Using three related positive
definite forms gives simultaneous changes of coordinates on the wires
of the term. The factors need not be invertible. -/

namespace GrowthGauge
open Matrix GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι 𝕜

private def upto (Q D : M) : ℕ → M
  | 0 => 0
  | k+1 => Q + Dᴴ * upto Q D k * D

private theorem diff (Q D : M) (k : ℕ) :
    upto Q D (k+1) - upto Q D k = (D^k)ᴴ * Q * D^k := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    change Q + Dᴴ * upto Q D (k+1) * D - (Q + Dᴴ * upto Q D k * D) = _
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ih,
      pow_succ, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private theorem upto_psd {Q : M} (hQ : Q.PosSemidef) (D : M) (k : ℕ) :
    (upto Q D k).PosSemidef := by
  induction k with
  | zero => exact PosSemidef.zero
  | succ k ih => exact hQ.add (ih.conjTranspose_mul_mul_same D)

theorem lyapunov {Q D : M} (hQ : Q.PosDef) (hD : IsNilpotent D) :
    ∃ G : M, G.PosDef ∧ G = Q + Dᴴ * G * D := by
  obtain ⟨k,hk⟩ := hD
  have he := diff Q D k
  rw [hk, Matrix.mul_zero, sub_eq_zero, upto] at he
  refine ⟨upto Q D k, ?_, he.symm⟩
  rw [← he]
  exact hQ.add_posSemidef ((upto_psd hQ.posSemidef D k).conjTranspose_mul_mul_same D)

private def step (A X : M) : M := 1 + Aᴴ * X * A

theorem gram {G : M} (h : G.PosDef) :
    ∃ X : M, IsUnit X.det ∧ G = Xᴴ * X := by
  obtain ⟨U,hu⟩ := GrowthSpectral.psdFactor h.posSemidef
  refine ⟨Uᴴ, ?_, by rw [conjTranspose_conjTranspose, ← hu]⟩
  rw [hu] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_right h.isUnit)

/-- Three coupled discrete Lyapunov equations, with arbitrary positive
definite inputs at each vertex. -/
theorem forms {A B C U V W : M} (h : IsNilpotent (A * (B * C)))
    (hu : U.PosDef) (hv : V.PosDef) (hw : W.PosDef) :
    ∃ G H J : M, G.PosDef ∧ H.PosDef ∧ J.PosDef ∧
      G = U + Cᴴ * J * C ∧ H = V + Aᴴ * G * A ∧ J = W + Bᴴ * H * B := by
  have hq := hw.add_posSemidef (hv.posSemidef.conjTranspose_mul_mul_same B)
  obtain ⟨G,hG,e⟩ := lyapunov (hu.add_posSemidef
    (hq.posSemidef.conjTranspose_mul_mul_same C)) h
  have hH := hv.add_posSemidef (hG.posSemidef.conjTranspose_mul_mul_same A)
  have hJ := hw.add_posSemidef (hH.posSemidef.conjTranspose_mul_mul_same B)
  refine ⟨_,_,_,hG,hH,hJ,?_,rfl,rfl⟩
  conv_lhs => rw [e]
  simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, add_assoc]

private theorem estimate {A X Y : M} (hy : IsUnit Y.det)
    (he : Yᴴ * Y = step A (Xᴴ * X)) :
    ‖X * A * Y⁻¹‖ ≤ Real.sqrt (Fintype.card ι) := by
  have ht : (X * A * Y⁻¹)ᴴ * (X * A * Y⁻¹) + Y⁻¹ᴴ * Y⁻¹ = 1 := by
    have hm := congrArg (fun Z => Y⁻¹ᴴ * Z * Y⁻¹) he
    dsimp only [step] at hm
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv Y hy,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_nonsing_inv Y hy,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, add_comm] at hm
    rw [conjTranspose_mul, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using hm.symm
  have hr := congrArg (fun Z => RCLike.re (Matrix.trace Z)) ht
  simp only [trace_add, trace_mul_comm _ (X * A * Y⁻¹), trace_mul_comm _ Y⁻¹,
    square_trace, map_add, RCLike.ofReal_re, trace_one, RCLike.natCast_re] at hr
  apply Real.le_sqrt_of_sq_le
  linarith only [hr, sq_nonneg ‖Y⁻¹‖]

theorem scaled {A B C : M} (h : IsNilpotent (A * (B * C))) :
    ∃ X Y Z : M, IsUnit X.det ∧ IsUnit Y.det ∧ IsUnit Z.det ∧
      ‖X * A * Y⁻¹‖ ≤ Real.sqrt (Fintype.card ι) ∧
      ‖Y * B * Z⁻¹‖ ≤ Real.sqrt (Fintype.card ι) ∧
      ‖Z * C * X⁻¹‖ ≤ Real.sqrt (Fintype.card ι) := by
  obtain ⟨G,H,J,hG,hH,hJ,eG,eH,eJ⟩ := forms h PosDef.one PosDef.one PosDef.one
  obtain ⟨X,hx,ex⟩ := gram hG
  obtain ⟨Y,hy,ey⟩ := gram hH
  obtain ⟨Z,hz,ez⟩ := gram hJ
  refine ⟨X,Y,Z,hx,hy,hz,estimate hy ?_,estimate hz ?_,estimate hx ?_⟩
  · rw [← ex, ← ey]; exact eH
  · rw [← ey, ← ez]; exact eJ
  · rw [← ez, ← ex]; exact eG

theorem shrink {A B C : M} (h : IsNilpotent (A * (B * C))) {ε : ℝ} (hε : 0 < ε) :
    ∃ X Y Z : M, IsUnit X.det ∧ IsUnit Y.det ∧ IsUnit Z.det ∧
      ‖X * A * Y⁻¹‖ * ‖Y * B * Z⁻¹‖ * ‖Z * C * X⁻¹‖ < ε := by
  let d := Real.sqrt (Fintype.card ι)
  let t := (d*d*d + 1)/ε
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have hh : IsNilpotent (((t : 𝕜) • A) * (B * C)) := by
    rw [Matrix.smul_mul]
    exact h.smul _
  obtain ⟨X,Y,Z,hx,hy,hz,ha,hb,hc⟩ := scaled hh
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, RCLike.norm_ofReal,
    abs_of_pos ht] at ha
  refine ⟨X,Y,Z,hx,hy,hz, (mul_lt_mul_iff_right₀ ht).mp ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  have hv : t * ε = d*d*d + 1 := div_mul_cancel₀ _ hε.ne'
  rw [hv]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hd) hc
    (norm_nonneg _) (mul_nonneg hd hd)) (lt_add_one _)

#print axioms lyapunov
#print axioms shrink
end
end GrowthGauge
