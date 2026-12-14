import SmithWeakLift
import Mathlib.Analysis.AbsoluteValue.Equivalence

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

def absolute (v : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp
  nonneg' x := by positivity
  eq_zero' x := by simp
  add_le' x y := NNReal.coe_le_coe.mpr ((v.map_add x y).trans
    (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)))

variable {S : Type} [Fintype S] [Nonempty S] (v : S → Valuation K ℝ≥0)
    (hn : ∀ i, (absolute (v i)).IsNontrivial)
    (hd : Pairwise fun i j => ¬(absolute (v i)).IsEquiv (absolute (v j)))

include hn hd in
theorem diagonal : Approx v (fun _ => RingHom.id K) := by
  intro x ε hε
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ ε univ_nonempty
  have hh := AbsoluteValue.denseRange_algebraMap_pi hn hd
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp hh
    (fun j => (WithAbs.equiv (absolute (v j))).symm (x j)) (ε i) (hε i)
  rw [dist_comm,dist_pi_lt_iff (hε i)] at ha
  refine ⟨a,fun j => ?_⟩
  have h := (ha j).trans_le (hi j (mem_univ j))
  rw [dist_eq_norm] at h
  exact h

def DenseImage (w : Valuation L ℝ≥0) (φ : K →+* L) : Prop :=
  ∀ x : L, ∀ ε : ℝ, 0 < ε → ∃ a : K, (w (φ a-x) : ℝ) < ε

variable {B : S → Type} [∀ i, Field (B i)]
    (w : ∀ i, Valuation (B i) ℝ≥0) (φ : ∀ i, K →+* B i)
    (hφ : ∀ i x, w i (φ i x) = v i x)
    (hD : ∀ i, DenseImage (w i) (φ i))

include hn hd hφ hD in
theorem weak : Approx w φ := by
  intro x ε hε
  choose b hb using fun i => hD i (x i) (ε i) (hε i)
  obtain ⟨a,ha⟩ := diagonal v hn hd b ε hε
  refine ⟨a,fun i => ?_⟩
  rw [show φ i a-x i = φ i (a-b i)+(φ i (b i)-x i) by rw [map_sub]; abel]
  rcases (w i).map_add' (φ i (a-b i)) (φ i (b i)-x i) with h|h
  · rw [hφ] at h
    exact (NNReal.coe_le_coe.mpr h).trans_lt (ha i)
  · exact (NNReal.coe_le_coe.mpr h).trans_lt (hb i)

#print axioms weak

end
end SmithGauge.Weak
