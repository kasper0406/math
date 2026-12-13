import GrowthCaps
import Mathlib.Tactic.Abel

/-! Positive trace pairing for the high directions of the overlap.
The large-direction projector need not commute with the covariance. -/
namespace GrowthHigh
open Matrix Finset GrowthTranspose
open scoped Kronecker ComplexOrder
noncomputable section

variable {I J τ : Type*} [Fintype I] [Fintype J] [Fintype τ] [DecidableEq I]

def partialCov (J : Finset τ) (g : τ → ℝ) (z : τ → I → ℂ) : Matrix I I ℂ :=
  ∑ t ∈ J, (g t : ℂ) • vecMulVec (z t) (star (z t))

def energy (J : Finset τ) (H : Matrix I I ℂ) (g c : τ → ℝ) (z : τ → I → ℂ) :=
  ∑ i ∈ J, ∑ j, g i * (g j * c j) * ‖star (z i) ⬝ᵥ (H *ᵥ z j)‖^2

omit [DecidableEq I] [Fintype τ] in
theorem partial_psd (J : Finset τ) (g : τ → ℝ) (z : τ → I → ℂ) (hg : ∀ t, 0 ≤ g t) :
    (partialCov J g z).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun t _ => ?_
  have h : (0:ℂ) ≤ (g t : ℂ) := RCLike.ofReal_nonneg.mpr (hg t)
  exact (posSemidef_vecMulVec_self_star (z t)).smul h

omit [DecidableEq I] in
theorem complement_psd (J : Finset τ) (g : τ → ℝ) (z : τ → I → ℂ) (hg : ∀ t, 0 ≤ g t) :
    (covariance g z - partialCov J g z).PosSemidef := by
  classical
  unfold covariance partialCov
  rw [← sum_sdiff_eq_sub (subset_univ J)]
  exact partial_psd _ _ _ hg

omit [DecidableEq I] in
theorem covariance_psd (g : τ → ℝ) (z : τ → I → ℂ) (hg : ∀ t, 0 ≤ g t) :
    (covariance g z).PosSemidef := partial_psd univ g z hg

omit [DecidableEq I] in
theorem quad_sandwich (H A : Matrix I I ℂ) (hH : Hᴴ=H) (x : I → ℂ) :
    quad (H*A*H) x = quad A (H *ᵥ x) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, hH, dotProduct_mulVec]

omit [DecidableEq I] [Fintype τ] in
theorem quad_partial (J : Finset τ) (g : τ → ℝ) (z : τ → I → ℂ) (x : I → ℂ) :
    quad (partialCov J g z) x = ↑(∑ i ∈ J, g i * ‖star (z i) ⬝ᵥ x‖^2) := by
  simp only [quad, partialCov, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, dotProduct_smul,
    Complex.ofReal_mul, Matrix.star_dotProduct x]

  have hm (a : ℂ) : MulOpposite.op a • star a = ↑(‖a‖^2) := by
    change star a * a = _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hm]

omit [DecidableEq I] in
theorem energy_eq (J : Finset τ) (H : Matrix I I ℂ) (g c : τ → ℝ)
    (z : τ → I → ℂ) (hH : Hᴴ=H) :
    (H * partialCov J g z * H * covariance (fun t => g t * c t) z).trace =
      ↑(energy J H g c z) := by
  rw [trace_cov, energy, sum_comm (s := J)]
  simp only [quad_sandwich _ _ hH, quad_partial, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The noncommuting step follows from positivity after congruence by
I + (I - H). Hermitian H suffices. -/
theorem sandwich_psd (H Z : Matrix I I ℂ) (hH : Hᴴ=H) (hz : Z.PosSemidef) :
    ((Z+Z) + ((1-H)*Z*(1-H) + (1-H)*Z*(1-H)) - H*Z*H).PosSemidef := by
  have he := hz.mul_mul_conjTranspose_same (1+(1-H))
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hH] at he
  convert he using 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one]
  abel

theorem high_psd (H G Z W : Matrix I I ℂ) (n : ℝ)
    (hH : Hᴴ=H) (hz : Z.PosSemidef) (hw : (Z-W).PosSemidef)
    (hZ : (((4*n:ℝ):ℂ) • (1:Matrix I I ℂ) + G - Z).PosSemidef)
    (hK : (((8*n:ℝ):ℂ) • (1:Matrix I I ℂ) - (1-H)*Z*(1-H)).PosSemidef) :
    (((24*n:ℝ):ℂ) • (1:Matrix I I ℂ) + (G+G) - H*W*H).PosSemidef := by
  have hm := hw.mul_mul_conjTranspose_same H
  rw [hH, Matrix.mul_sub, Matrix.sub_mul] at hm
  have hs := (((hZ.add hZ).add (hK.add hK)).add (sandwich_psd H Z hH hz)).add hm
  have he : ((24*n:ℝ):ℂ) = (((4*n:ℝ):ℂ) + ((4*n:ℝ):ℂ)) +
      (((8*n:ℝ):ℂ) + ((8*n:ℝ):ℂ)) := by
    simp only [← Complex.ofReal_add]
    congr 1
    ring
  rw [he, add_smul, add_smul, add_smul]
  convert hs using 1
  abel

theorem high_pair (H G Z W T : Matrix I I ℂ) (n : ℝ)
    (hH : Hᴴ=H) (hz : Z.PosSemidef) (hw : (Z-W).PosSemidef) (ht : T.PosSemidef)
    (hZ : (((4*n:ℝ):ℂ) • (1:Matrix I I ℂ) + G - Z).PosSemidef)
    (hK : (((8*n:ℝ):ℂ) • (1:Matrix I I ℂ) - (1-H)*Z*(1-H)).PosSemidef) :
    (H*W*H*T).trace.re ≤ 24*n*T.trace.re + 2*(G*T).trace.re := by
  have he := GrowthSpectral.trace_mul_psd (high_psd H G Z W n hH hz hw hZ hK) ht
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul,
    trace_sub, trace_add, trace_smul, trace_add, smul_eq_mul, map_sub, map_add, map_add,
    ← RCLike.ofReal_eq_complex_ofReal, RCLike.re_ofReal_mul] at he
  rw [two_mul]
  exact sub_nonneg.mp he

/-- Trace bound for the weighted double sum on one leg. No commutation
of H with the full or restricted covariance is required. -/
theorem energy_bound (J : Finset τ) (H G : Matrix I I ℂ) (n : ℝ)
    (g c : τ → ℝ) (z : τ → I → ℂ) (hH : Hᴴ=H)
    (hg : ∀ t, 0 ≤ g t) (hc : ∀ t, 0 ≤ c t)
    (hZ : (((4*n:ℝ):ℂ) • (1:Matrix I I ℂ) + G - covariance g z).PosSemidef)
    (hK : (((8*n:ℝ):ℂ) • (1:Matrix I I ℂ) -
        (1-H)*covariance g z*(1-H)).PosSemidef) :
    let T := covariance (fun t => g t * c t) z
    energy J H g c z ≤ 24*n*T.trace.re + 2*(G*T).trace.re := by
  have he := high_pair H G (covariance g z) (partialCov J g z)
    (covariance (fun t => g t * c t) z) n hH (covariance_psd g z hg)
    (complement_psd J g z hg) (covariance_psd _ _ fun t => mul_nonneg (hg t) (hc t)) hZ hK
  rw [energy_eq J H g c z hH, Complex.ofReal_re] at he
  exact he

omit [DecidableEq I] in
theorem energy_nonneg (J : Finset τ) (H : Matrix I I ℂ)
    (g c : τ → ℝ) (z : τ → I → ℂ) (hg : ∀ t, 0 ≤ g t) (hc : ∀ t, 0 ≤ c t) :
    0 ≤ energy J H g c z :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hg i) (mul_nonneg (hg j) (hc j))) (sq_nonneg _)

omit [Fintype J] [DecidableEq I] in
theorem covariance_congr (L : Matrix J I ℂ) (g : τ → ℝ) (z : τ → I → ℂ) :
    L * covariance g z * Lᴴ = covariance g (fun t => L *ᵥ z t) := by
  simp only [covariance, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [DecidableEq I] in
theorem pair_congr (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hq : Qᴴ=Q) (x : I → ℂ) (y : J → ℂ) :
    (P ⊗ₖ Qᵀ) *ᵥ pair x (star y) = pair (P *ᵥ x) (star (Q *ᵥ y)) := by
  funext ⟨i,j⟩
  have he (k : J) : star (Q j k) = Q k j := congrArg (fun M => M k j) hq
  simp only [pair, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply, Pi.star_apply, star_sum, star_mul, he, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  ring

omit [DecidableEq I] in
theorem compress_covariance (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hp : Pᴴ=P) (hq : Qᴴ=Q) (g : τ → ℝ) (x : τ → I → ℂ) (y : τ → J → ℂ) :
    GrowthCaps.compress P Q (covariance g (fun t => pair (x t) (star (y t)))) =
      covariance g (fun t => pair (P *ᵥ x t) (star (Q *ᵥ y t))) := by
  have h := covariance_congr (P ⊗ₖ Qᵀ) g (fun t => pair (x t) (star (y t)))
  rw [conjTranspose_kronecker, hp, conjTranspose_transpose_eq_transpose_conjTranspose, hq] at h
  simp only [pair_congr _ _ hq] at h
  exact h

omit [DecidableEq I] in
theorem entry_bound (H : Matrix I I ℂ) (ha : Hᴴ=H) (hi : H*H=H)
    (x y : I → ℂ) (s r : ℝ) (hx : mass (H *ᵥ x) ≤ s) (hy : mass (H *ᵥ y) ≤ r) :
    ‖star x ⬝ᵥ (H *ᵥ y)‖ ≤ Real.sqrt s * Real.sqrt r := by
  have hc := cauchy (H *ᵥ x) (H *ᵥ y)
  rw [star_mulVec, ha, ← dotProduct_mulVec, mulVec_mulVec, hi] at hc
  rw [← Real.sqrt_mul ((GrowthWitness.mass_nonneg _).trans hx)]
  exact Real.le_sqrt_of_sq_le (hc.trans (mul_le_mul hx hy (GrowthWitness.mass_nonneg _)
    ((GrowthWitness.mass_nonneg _).trans hx)))

omit [Fintype τ] in
private theorem triple (J : Finset τ) (p : τ → ℝ) (a b c : τ → ℂ) (w : τ → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i ∈ J, ‖c i‖ ≤ Real.sqrt s * w i) :
    ‖∑ i ∈ J, (p i : ℂ) * (a i * (b i * c i))‖^2 ≤
      s * ((∑ i ∈ J, p i * w i * ‖a i‖^2) * (∑ i ∈ J, p i * w i * ‖b i‖^2)) := by
  let f := fun i => Real.sqrt (p i * w i) * ‖a i‖
  let g := fun i => Real.sqrt (p i * w i) * ‖b i‖
  have he : ‖∑ i ∈ J, (p i : ℂ) * (a i * (b i * c i))‖ ≤ Real.sqrt s * ∑ i ∈ J, f i * g i := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i),
      norm_mul, norm_mul]
    calc
      _ ≤ p i * (‖a i‖ * (‖b i‖ * (Real.sqrt s * w i))) := by
        have := hp i
        gcongr
        exact hc i hi
      _ = Real.sqrt s * ((Real.sqrt (p i * w i))^2 * (‖a i‖ * ‖b i‖)) := by
        rw [Real.sq_sqrt (mul_nonneg (hp i) (hw i))]
        ring
      _ = _ := by unfold f g; ring
  have hcauchy := sum_mul_sq_le_sq_mul_sq J f g
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow, Real.sq_sqrt hs]
  apply mul_le_mul_of_nonneg_left _ hs
  have hsq i := Real.sq_sqrt (mul_nonneg (hp i) (hw i))
  simpa only [f,g,mul_pow,hsq] using hcauchy

omit [DecidableEq I] in
/-- The good-set versus full-sum estimate. Only the third leg needs
a small projected norm on the good set. -/
theorem overlap_sq {K : Type*} [Fintype K] (T : Finset τ)
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (C : Matrix K K ℂ)
    (g r : τ → ℝ) (x : τ → I → ℂ) (y : τ → J → ℂ) (z : τ → K → ℂ) (s : ℝ)
    (hg : ∀ t, 0 ≤ g t) (hs : 0 ≤ s) (ha : Cᴴ=C) (hi : C*C=C)
    (hx : ∀ t ∈ T, mass (C *ᵥ z t) ≤ s) (hy : ∀ t, mass (C *ᵥ z t) ≤ r t) :
    ‖∑ i ∈ T, ∑ j, ((g i * g j : ℝ) : ℂ) *
      ((star (x i) ⬝ᵥ (A *ᵥ x j)) *
       ((star (y i) ⬝ᵥ (B *ᵥ y j)) * (star (z i) ⬝ᵥ (C *ᵥ z j))))‖^2 ≤
      s * (energy T A g (fun t => Real.sqrt (r t)) x *
           energy T B g (fun t => Real.sqrt (r t)) y) := by
  have he := triple (T ×ˢ univ)
    (fun p : τ × τ => g p.1 * g p.2)
    (fun p => star (x p.1) ⬝ᵥ (A *ᵥ x p.2))
    (fun p => star (y p.1) ⬝ᵥ (B *ᵥ y p.2))
    (fun p => star (z p.1) ⬝ᵥ (C *ᵥ z p.2))
    (fun p => Real.sqrt (r p.2)) s hs (fun p => mul_nonneg (hg p.1) (hg p.2))
    (fun _ => Real.sqrt_nonneg _) (fun p hp =>
      entry_bound C ha hi _ _ _ _ (hx p.1 (mem_product.mp hp).1) (hy p.2))
  simpa only [sum_product, energy, mul_assoc] using he

/-- A scalar identity bound survives orthogonal compression. -/
theorem compress_cap (L E Z : Matrix I I ℂ) (d : ℝ)
    (hl : Lᴴ=L) (hi : L*L=L) (hd : 0 ≤ d)
    (h : ((d:ℂ) • (1:Matrix I I ℂ) + E - Z).PosSemidef) :
    ((d:ℂ) • (1:Matrix I I ℂ) + L*E*L - L*Z*L).PosSemidef := by
  have hc := posSemidef_self_mul_conjTranspose (1-L)
  rw [conjTranspose_sub, conjTranspose_one, hl, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.one_mul, hi, sub_self, sub_zero] at hc
  have he := h.mul_mul_conjTranspose_same L
  rw [hl, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, hi] at he
  have hd' : (0:ℂ) ≤ (d:ℂ) := RCLike.ofReal_nonneg.mpr hd
  have hs := he.add (hc.smul hd')
  rw [smul_sub] at hs
  convert hs using 1
  abel

#print axioms high_psd
#print axioms high_pair
#print axioms energy_eq
#print axioms energy_bound
#print axioms compress_covariance
#print axioms overlap_sq
#print axioms compress_cap
end
end GrowthHigh
