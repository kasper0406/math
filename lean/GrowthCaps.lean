import GrowthWitness

/-! Simultaneous compression of three covariances around a cycle.
A shared physical projection acts in its ordinary representation on
one incident leg and in the conjugate representation on the other. -/
namespace GrowthCaps
open Matrix GrowthTranspose GrowthWitness
open scoped Kronecker ComplexOrder
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- An orthogonal projector of codimension at most k. -/
def Projector (U : Matrix I I ℂ) (k : ℝ) : Prop :=
  Uᴴ = U ∧ U * U = U ∧ (1-U).trace.re ≤ k

/-- On a vectorized matrix the second slot is conjugated. For a
Hermitian projection V, the conjugate of V is Vᵀ. -/
def compress (U : Matrix I I ℂ) (V : Matrix J J ℂ) (A : Matrix (I × J) (I × J) ℂ) :=
  (U ⊗ₖ Vᵀ) * A * (U ⊗ₖ Vᵀ)

def Capped (G : Matrix (I × J) (I × J) ℂ) (d : ℝ) : Prop :=
  G.PosSemidef ∧
  (∀ x, (quad (leftTrace G) x).re ≤ d * mass x) ∧
  (∀ y, (quad (rightTrace G) y).re ≤ d * mass y)

theorem compressed (U : Matrix I I ℂ) (V : Matrix J J ℂ) (A : Matrix (I × J) (I × J) ℂ)
    (d k : ℝ) (hu : Projector U k) (hv : Projector V k) (hA : A.PosSemidef)
    (hl : ((d:ℂ) • (1:Matrix I I ℂ) - U * leftTrace A * U).PosSemidef)
    (hr : ((d:ℂ) • (1:Matrix J J ℂ) - Vᵀ * rightTrace A * Vᵀ).PosSemidef) :
    Capped (compress U V A) d := by
  have ha : Vᵀᴴ = Vᵀ := by rw [conjTranspose_transpose_eq_transpose_conjTranspose, hv.1]
  have hi : Vᵀ * Vᵀ = Vᵀ := by rw [← transpose_mul, hv.2.1]
  exact compressed_caps A U Vᵀ d hA hu.1 ha hu.2.1 hi hl hr

/-- Two incident trace budgets per site suffice. Each site has a single
projector, used consistently by the adjacent covariances. -/
theorem cycle (A : Matrix (I × J) (I × J) ℂ) (B : Matrix (J × K) (J × K) ℂ)
    (C : Matrix (K × I) (K × I) ℂ) (d k : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (ha : A.trace.re + C.trace.re ≤ d*k) (hb : B.trace.re + A.trace.re ≤ d*k)
    (hc : C.trace.re + B.trace.re ≤ d*k) :
    ∃ (U : Matrix I I ℂ) (V : Matrix J J ℂ) (W : Matrix K K ℂ),
      Projector U k ∧ Projector V k ∧ Projector W k ∧
      Capped (compress U V A) d ∧ Capped (compress V W B) d ∧ Capped (compress W U C) d := by
  obtain ⟨U,hu,iu,tu,al,cr⟩ := adjacent A C d k hA hC hd hk ha
  obtain ⟨V,hv,iv,tv,bl,ar⟩ := adjacent B A d k hB hA hd hk hb
  obtain ⟨W,hw,iw,tw,cl,br⟩ := adjacent C B d k hC hB hd hk hc
  have pu : Projector U k := ⟨hu,iu,tu⟩
  have pv : Projector V k := ⟨hv,iv,tv⟩
  have pw : Projector W k := ⟨hw,iw,tw⟩
  exact ⟨U,V,W,pu,pv,pw,compressed U V A d k pu pv hA al ar,
    compressed V W B d k pv pw hB bl br,compressed W U C d k pw pu hC cl cr⟩

/-- Numerical specialization for the excess covariance of each factor. -/
theorem simultaneous (A B C : Matrix (I × I) (I × I) ℂ) (n D : ℝ)
    (hn : 0 < n) (hD : 0 ≤ D)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (ha : A.trace.re ≤ 680*D) (hb : B.trace.re ≤ 680*D) (hc : C.trace.re ≤ 680*D) :
    ∃ U V W : Matrix I I ℂ,
      Projector U (n/256) ∧ Projector V (n/256) ∧ Projector W (n/256) ∧
      Capped (compress U V A) (348160*D/n) ∧ Capped (compress V W B) (348160*D/n) ∧
      Capped (compress W U C) (348160*D/n) := by
  have he : 348160*D/n * (n/256) = 1360*D := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
    ring
  apply cycle A B C (348160*D/n) (n/256) (by positivity) (by positivity) hA hB hC
  all_goals rw [he]; linarith only [ha,hb,hc]

#print axioms compressed
#print axioms cycle
#print axioms simultaneous
end
end GrowthCaps
