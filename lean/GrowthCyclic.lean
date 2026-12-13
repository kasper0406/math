import GrowthIndefinite
import GrowthHigh
import GrowthLow

/-! Simultaneous covariance estimates from a normalized complex matrix
multiplication identity. The same three physical subspaces work for every
subsequent reweighting on all legs. -/
namespace GrowthCyclic
open Matrix GrowthFrame GrowthTranspose GrowthWitness GrowthCaps Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

abbrev Rows (ι τ : Type*) := τ → Matrix Unit ι ℂ
abbrev Mat (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

def col (u : Rows ι τ) (t : τ) (i : ι) := star (u t () i)
def arm (u v : Rows ι τ) (t : τ) := (u t)ᴴ * v t
def physical (U V : Matrix ι ι ℂ) : Mat ι := U ⊗ₖ Vᵀ
def vectors (U V : Matrix ι ι ℂ) (u v : Rows ι τ) (t : τ) :=
  pair (U *ᵥ col u t) (star (V *ᵥ col v t))
def flat (A : τ → Matrix ι ι ℂ) : Matrix (ι × ι) τ ℂ := Matrix.of fun i t => A t i.1 i.2

omit [Fintype ι] [Fintype τ] in
theorem arm_entry (u v : Rows ι τ) (t : τ) (i : ι × ι) :
    arm u v t i.1 i.2 = pair (col u t) (star (col v t)) i := by
  simp [arm,Matrix.mul_apply,pair,col]

omit [Fintype τ] in
theorem col_mass (u : Rows ι τ) (t : τ) : mass (col u t) = ‖u t‖^2 := by
  simp [mass,col,GrowthAlignment.rowSquare]

omit [Fintype τ] in
theorem projected_mass (U : Matrix ι ι ℂ) (hu : Uᴴ=U) (hi : U*U=U)
    (x : ι → ℂ) : mass (U *ᵥ x) ≤ mass x := by
  let A : Matrix ι Unit ℂ := Matrix.of fun i _ => x i
  have h := proj_contract U hu hi A
  simpa only [GrowthAlignment.rowSquare, Fintype.sum_unique, A, Matrix.mul_apply,
    Matrix.of_apply, mass, mulVec,dotProduct] using h

omit [Fintype τ] in
theorem vectors_mass (U V : Matrix ι ι ℂ) (u v : Rows ι τ)
    (hu : Uᴴ=U) (hi : U*U=U) (hv : Vᴴ=V) (hj : V*V=V)
    (hu' : ∀ t, ‖u t‖ = 1) (hv' : ∀ t, ‖v t‖ = 1) (t : τ) :
    mass (U *ᵥ col u t) * mass (V *ᵥ col v t) ≤ 1 := by
  refine (mul_le_mul (projected_mass U hu hi _) (projected_mass V hv hj _)
    (mass_nonneg _) (mass_nonneg _)).trans ?_
  simp [col_mass,hu',hv']

omit [Fintype ι] in
theorem frame_cov (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (u v : Rows ι τ) :
    X g (arm u v) * (X g (arm u v))ᴴ =
      covariance g (fun t => pair (col u t) (star (col v t))) := by
  ext i j : 1
  simp only [Matrix.mul_apply, X, Matrix.of_apply, conjTranspose_apply, star_mul,
    arm_entry,covariance, Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  apply sum_congr rfl
  intro t _
  have h : (Real.sqrt (g t) : ℂ)^2 = g t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hg _)]
  have hr : star (Real.sqrt (g t) : ℂ) = (Real.sqrt (g t) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  change (↑(Real.sqrt (g t)) : ℂ) * _ * (_ * star (↑(Real.sqrt (g t)) : ℂ)) =
    (↑(g t) : ℂ) * _
  rw [hr,← h]
  ring_nf
  rfl

theorem physical_proj (U V : Matrix ι ι ℂ)
    (hu : Uᴴ=U) (hi : U*U=U) (hv : Vᴴ=V) (hj : V*V=V) :
    (physical U V)ᴴ = physical U V ∧ physical U V * physical U V = physical U V := by
  unfold physical
  constructor
  · rw [conjTranspose_kronecker,conjTranspose_transpose_eq_transpose_conjTranspose,hu,hv]
  · rw [← mul_kronecker_mul,← transpose_mul,hi,hj]

theorem projected_cov (U V : Matrix ι ι ℂ) (hu : Uᴴ=U) (hv : Vᴴ=V)
    (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (u v : Rows ι τ) :
    compress U V (X g (arm u v) * (X g (arm u v))ᴴ) =
      covariance g (vectors U V u v) := by
  rw [frame_cov g hg]
  exact GrowthHigh.compress_covariance U V hu hv g (col u) (col v)


variable [DecidableEq ι]

/-- At each leg, the compressed covariance lies between G and
4n I + G. The same G controls every real reweighting. -/
structure Controlled (g : τ → ℝ) (U V : Matrix ι ι ℂ) (u v : Rows ι τ)
    (n D d : ℝ) (G : Mat ι) : Prop where
  caps : Capped G d
  dominated : (covariance g (vectors U V u v) - G).PosSemidef
  upper : (((4*n:ℝ):ℂ) • (1 : Mat ι) + G - covariance g (vectors U V u v)).PosSemidef
  weighted : ∀ c : τ → ℝ,
    ‖(G * covariance (fun t => g t * c t) (vectors U V u v)).trace‖^2 ≤
      (∑ t, g t * c t ^ 2) * (16*n^2*(∑ t, g t) + 1700*d^2*D)

theorem control (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (U V : Matrix ι ι ℂ) (u v : Rows ι τ)
    (n D d : ℝ) (hn : 0 ≤ n) (hD : 0 ≤ D) (hd : 0 < d) (hu : Projector U (n/256))
    (hv : Projector V (n/256)) (hu' : ∀ t, ‖u t‖ = 1) (hv' : ∀ t, ‖v t‖ = 1)
    (W Y : Matrix (ι × ι) τ ℂ) (he : W*Yᴴ = (n:ℂ) • 1)
    (hxy : ‖W-Y‖^2 ≤ 2*D) (hxz : ‖W-X g (arm u v)‖^2 ≤ 338*D)
    (E : Mat ι) (hcap : Capped (compress U V E) d)
    (hl : (X g (arm u v) * (X g (arm u v))ᴴ - E).PosSemidef)
    (hh : (((4*n:ℝ):ℂ) • (1 : Mat ι) + E - X g (arm u v) * (X g (arm u v))ᴴ).PosSemidef) :
    Controlled g U V u v n D d (compress U V E) := by
  obtain ⟨hp,hi⟩ := physical_proj U V hu.1 hu.2.1 hv.1 hv.2.1
  have hc := projected_cov U V hu.1 hv.1 g hg u v
  have hdom := hl.mul_mul_conjTranspose_same (physical U V)
  rw [hp, Matrix.mul_sub,Matrix.sub_mul] at hdom
  have hh' := GrowthHigh.compress_cap (physical U V) E _ (4*n) hp hi (by positivity) hh
  have heq : compress U V (compress U V E) = compress U V E := by
    change physical U V * (physical U V * E * physical U V) * physical U V = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.mul_assoc,hi]
    rfl
  refine ⟨hcap,by rw [← hc]; exact hdom,by rw [← hc]; exact hh',?_⟩
  exact GrowthIndefinite.weighted W Y _ U V (compress U V E) n D d hn hd he hxy hxz
    hu.2.1 hv.2.1 heq hcap g (fun t => U *ᵥ col u t) (fun t => V *ᵥ col v t) hg
    (vectors_mass U V u v hu.1 hu.2.1 hv.1 hv.2.1 hu' hv') hc hdom hD

/-- A direct squared bound on the Frobenius energy, with no unspecified
constant. The weighted statement is stronger. -/
theorem Controlled.fourth {g : τ → ℝ} {U V : Matrix ι ι ℂ} {u v : Rows ι τ}
    {n D d : ℝ} {G : Mat ι} (h : Controlled g U V u v n D d G) :
    (frobSq G)^2 ≤ (∑ t, g t) * (16*n^2*(∑ t, g t) + 1700*d^2*D) := by
  have ht := GrowthSpectral.trace_square_le h.caps.1 h.dominated
  change (G*G).trace.re ≤ _ at ht
  rw [trace_square G h.caps.1.isHermitian.eq,Complex.ofReal_re] at ht
  refine (pow_le_pow_left₀ (show 0 ≤ frobSq G from sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (ht.trans (Complex.re_le_norm _)) 2).trans ?_
  simpa only [one_pow,mul_one] using h.weighted (fun _ => 1)

variable (A B C : τ → Matrix ι ι ℂ) (g : τ → ℝ)
  (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
  (hc : ∀ t, ‖C t‖ = 1)
  (hid : ∑ t, (g t : ℂ) • term (A t) (B t) (C t) = 1)
include hg ha hb hc hid

/-- Starting with the normalized multiplication identity, choose cyclic
unit rows and three common physical projections, with small Frobenius
correction and uniform control on the three projected covariances. -/
theorem simultaneous (hn : 0 < (Fintype.card ι : ℝ))
    (hD : 0 < (∑ t, g t) - (Fintype.card ι : ℝ)^3) :
    let n : ℝ := Fintype.card ι
    let D := (∑ t, g t) - n^3
    let d := 348160*D/n
    ∃ (u v w : Rows ι τ) (U V W : Matrix ι ι ℂ) (G H F : Mat ι),
      (∀ t, ‖u t‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧ (∀ t, ‖w t‖ = 1) ∧
      ‖X g A - X g (arm u v)‖^2 ≤ 338*D ∧ ‖X g B - X g (arm v w)‖^2 ≤ 338*D ∧
      ‖X g C - X g (arm w u)‖^2 ≤ 338*D ∧
      Projector U (n/256) ∧ Projector V (n/256) ∧ Projector W (n/256) ∧
      Controlled g U V u v n D d G ∧ Controlled g V W v w n D d H ∧
      Controlled g W U w u n D d F := by
  intro n D d
  have hd : 0 < d := div_pos (mul_pos (by norm_num) hD) hn
  have hid' := cycleId A B C g hid
  have hid'' := cycleId B C A g hid'
  obtain ⟨u,v,w,hu,hv,hw,hA,hB,hC⟩ := alignedFrames A B C g hg ha hb hc hid
  obtain ⟨E,hE,lE,kE,tE⟩ := GrowthSpectral.approxCovariance A B C g hg ha hb hc hid
    (X g (arm u v)) hA
  obtain ⟨F,hF,lF,kF,tF⟩ := GrowthSpectral.approxCovariance B C A g hg hb hc ha hid'
    (X g (arm v w)) hB
  obtain ⟨G,hG,lG,kG,tG⟩ := GrowthSpectral.approxCovariance C A B g hg hc ha hb hid''
    (X g (arm w u)) hC
  obtain ⟨U,V,W,hU,hV,hW,cE,cF,cG⟩ := GrowthCaps.simultaneous E F G n D hn hD.le
    hE hF hG tE tF tG
  refine ⟨u,v,w,U,V,W,compress U V E,compress V W F,compress W U G,
    hu,hv,hw,hA,hB,hC,hU,hV,hW,?_,?_,?_⟩
  · exact control g hg U V u v n D d hn.le hD.le hd hU hV hu hv
      (X g A) (Y g B C) (by simpa [n] using frame A B C g hg hid)
      (defectFrame A B C g hg ha hb hc hid) hA E cE lE kE
  · exact control g hg V W v w n D d hn.le hD.le hd hV hW hv hw
      (X g B) (Y g C A) (by simpa [n] using frame B C A g hg hid')
      (defectFrame B C A g hg hb hc ha hid') hB F cF lF kF
  · exact control g hg W U w u n D d hn.le hD.le hd hW hU hw hu
      (X g C) (Y g A B) (by simpa [n] using frame C A B g hg hid'')
      (defectFrame C A B g hg hc ha hb hid'') hC G cG lG kG

#print axioms control
#print axioms Controlled.fourth
#print axioms simultaneous
end
end GrowthCyclic
