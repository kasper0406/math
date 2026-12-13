import TreeSmith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Right derivatives of finite maxima of log magnitudes and of edge costs. -/
namespace SmithVariation
open Filter Set Real Finset
open scoped Topology NNReal
noncomputable section

variable {I J : Type*} [Finite I] [Finite J]

/-- Zero minors are omitted. All uses have a positive top magnitude. -/
def logMax (w : I → J → ℝ≥0) (c : I → J → ℝ) (t : ℝ) : ℝ :=
  sSup {z | ∃ i j, 0 < w i j ∧ log (w i j) + t * c i j = z}

/-- To the right of zero the largest active slope gives an exact affine
formula. Finiteness lets us exclude all inactive entries at once. -/
theorem affine (w : I → J → ℝ≥0) (c : I → J → ℝ) {D : ℝ≥0} (hD : 0 < D)
    (hu : ∀ i j, w i j ≤ D) {x : ℝ}
    (hx : IsGreatest {r | ∃ i j, w i j = D ∧ c i j = r} x) :
    logMax w c =ᶠ[𝓝[Ici (0:ℝ)] 0] fun t => log D + t * x := by
  have he : ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, ∀ i j, 0 < w i j →
      log (w i j) + t * c i j ≤ log D + t * x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hw : 0 < w i j
    · rcases (hu i j).eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht _
        rw [h]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hx.2 ⟨i,j,h,rfl⟩) ht) _
      · have hl := log_lt_log (NNReal.coe_pos.mpr hw) (NNReal.coe_lt_coe.mpr h)
        have h₁ : ContinuousAt (fun t : ℝ => log (w i j) + t * c i j) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        have h₂ : ContinuousAt (fun t : ℝ => log D + t * x) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        filter_upwards [(h₁.eventually_lt h₂ (by simpa using hl)).filter_mono
          (nhdsWithin_le_nhds (s := Ici 0))] with t ht _
        exact ht.le
    · exact Eventually.of_forall fun _ h => (hw h).elim
  obtain ⟨i,j,hij,hc⟩ := hx.1
  filter_upwards [he] with t ht
  apply IsGreatest.csSup_eq
  exact ⟨⟨i,j,hij.symm ▸ hD,by rw [hij,hc]⟩,by
    rintro z ⟨a,b,h,rfl⟩
    exact ht a b h⟩

theorem rightSlope (w : I → J → ℝ≥0) (c : I → J → ℝ) {D : ℝ≥0} (hD : 0 < D)
    (hu : ∀ i j, w i j ≤ D) {x : ℝ}
    (hx : IsGreatest {r | ∃ i j, w i j = D ∧ c i j = r} x) :
    HasDerivWithinAt (logMax w c) x (Ici 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => log D + t * x) x 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const x).const_add (log D))
  exact h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (affine w c hD hu hx) ((mem_Ici.mpr le_rfl))

/-- A positive, attained maximum suffices for a right derivative, even at ties. -/
theorem existsSlope (w : I → J → ℝ≥0) (c : I → J → ℝ) {D : ℝ≥0} (hD : 0 < D)
    (hu : ∀ i j, w i j ≤ D) (hm : ∃ i j, w i j = D) :
    logMax w c 0 = log D ∧ DifferentiableWithinAt ℝ (logMax w c) (Ici 0) 0 := by
  let S := {r | ∃ i j, w i j = D ∧ c i j = r}
  obtain ⟨i,j,h⟩ := hm
  have hn : S.Nonempty := ⟨c i j,i,j,h,rfl⟩
  have hf : S.Finite := (Set.finite_range (Function.uncurry c)).subset (by
    rintro r ⟨a,b,_,rfl⟩
    exact ⟨(a,b),rfl⟩)
  obtain ⟨x,hx₁,hx₂⟩ := Finset.exists_max_image hf.toFinset id (by simpa using hn)
  have hx : IsGreatest S x := ⟨hf.mem_toFinset.mp hx₁, fun y hy =>
    hx₂ y (hf.mem_toFinset.mpr hy)⟩
  have h0 := (affine w c hD hu hx).eq_of_nhdsWithin (mem_Ici.mpr le_rfl)
  exact ⟨by simpa using h0,(rightSlope w c hD hu hx).differentiableWithinAt⟩

def slope (f : ℝ → ℝ) := derivWithin f (Ici 0) 0

def inc (D : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) := D (i+1) t - D i t

/-- Log of the power sum norm. D k is the log of the top k-fold product. -/
def edge (n : ℕ) (p : ℝ) (D : ℕ → ℝ → ℝ) (t : ℝ) :=
  log (∑ i ∈ range n, exp (p * inc D i t)) / p

def weight (n : ℕ) (p : ℝ) (l : ℕ → ℝ) (i : ℕ) :=
  if i < n then exp (p*l i) / (∑ j ∈ range n, exp (p*l j)) else 0

theorem edgeDeriv {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (D : ℕ → ℝ → ℝ) (l : ℕ → ℝ)
    (hD : ∀ k ≤ n, DifferentiableWithinAt ℝ (D k) (Ici 0) 0)
    (hl : ∀ i < n, inc D i 0 = l i) :
    HasDerivWithinAt (edge n p D)
      (∑ i ∈ range n, weight n p l i * (slope (D (i+1)) - slope (D i))) (Ici 0) 0 := by
  let Z := ∑ j ∈ range n, exp (p*l j)
  have hz : 0 < Z := sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')
  have hf (i : ℕ) (hi : i ∈ range n) :
      HasDerivWithinAt (fun t => exp (p * inc D i t))
        (exp (p*l i) * (p * (slope (D (i+1)) - slope (D i)))) (Ici 0) 0 := by
    have hu := mem_range.mp hi
    rw [← hl i hu]
    exact (((hD _ hu).hasDerivWithinAt.sub
      (hD i hu.le).hasDerivWithinAt).const_mul p).exp
  have ht := HasDerivWithinAt.fun_sum hf
  have he : (∑ i ∈ range n, exp (p * inc D i 0)) = Z :=
    sum_congr rfl fun i hi => by rw [hl i (mem_range.mp hi)]
  have hg := (ht.log (by simpa only [he] using hz.ne')).div_const p
  rw [he, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul] at hg
  convert hg using 1
  · rfl
  apply sum_congr rfl
  intro i hi
  rw [weight, ite_eq_left (mem_range.mp hi)]
  change exp (p*l i) / Z * _ = _
  field_simp

/-- The soft weights have the same strict drops as the log magnitudes,
with an extra terminal drop to zero. -/
theorem weightOrder {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (l : ℕ → ℝ)
    (hl : ∀ i, i+1 < n → l (i+1) ≤ l i) :
    (∀ i < n, weight n p l (i+1) ≤ weight n p l i) ∧
    (∀ i < n, weight n p l (i+1) < weight n p l i → i+1 = n ∨ l (i+1) < l i) := by
  have hz : 0 < ∑ j ∈ range n, exp (p*l j) :=
    sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')
  constructor
  · intro i hi
    rw [weight, weight, ite_eq_left hi]
    split
    next ht =>
      exact div_le_div_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hl i ht) hp.le)) hz.le
    next => exact (div_pos (exp_pos _) hz).le
  · intro i hi hd
    by_cases ht : i+1 < n
    · rw [weight, weight, ite_eq_left hi, ite_eq_left ht] at hd
      exact Or.inr ((mul_lt_mul_iff_right₀ hp).mp
        (exp_lt_exp.mp ((div_lt_div_iff_of_pos_right hz).mp hd)))
    · exact Or.inl (by omega)

/-- Equality of the actual right derivatives. At an interior tie no
hypothesis is made on the relation between the three prefix slopes. -/
theorem splitEdge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (l : ℕ → ℝ) (hl : ∀ i, i+1 < n → l (i+1) ≤ l i)
    (D L R : ℕ → ℝ → ℝ)
    (valid : ∀ F ∈ ({D,L,R} : Set (ℕ → ℝ → ℝ)), slope (F 0) = 0 ∧
      (∀ k ≤ n, DifferentiableWithinAt ℝ (F k) (Ici 0) 0) ∧
      (∀ i < n, inc F i 0 = l i))
    (hgap : ∀ i < n, (i+1 = n ∨ l (i+1) < l i) →
      slope (D (i+1)) = slope (L (i+1)) + slope (R (i+1))) :
    slope (edge n p D) = slope (edge n p L) + slope (edge n p R) := by
  obtain ⟨d0,hd,ed⟩ := valid D (by simp)
  obtain ⟨l0,hl',el⟩ := valid L (by simp)
  obtain ⟨r0,hr,er⟩ := valid R (by simp)
  obtain ⟨hw,hw'⟩ := weightOrder hn hp l hl
  unfold slope
  rw [(edgeDeriv hn hp D l hd ed).derivWithin (uniqueDiffWithinAt_Ici _),
    (edgeDeriv hn hp L l hl' el).derivWithin (uniqueDiffWithinAt_Ici _),
    (edgeDeriv hn hp R l hr er).derivWithin (uniqueDiffWithinAt_Ici _)]
  refine TreeSmith.splitSlope n (weight n p l)
    (fun i => slope (D (i+1)) - slope (D i))
    (fun i => slope (L (i+1)) - slope (L i))
    (fun i => slope (R (i+1)) - slope (R i)) (by simp [weight]) hw ?_
  intro i hi hg
  rw [sum_range_sub (fun k => slope (D k)), sum_range_sub (fun k => slope (L k)),
    sum_range_sub (fun k => slope (R k)), d0, l0, r0, sub_zero, sub_zero, sub_zero]
  exact hgap i hi (hw' i hi hg)

#print axioms affine
#print axioms rightSlope
#print axioms existsSlope
#print axioms edgeDeriv
#print axioms weightOrder
#print axioms splitEdge
end
end SmithVariation
