import GrowthTripleBase

/-! Orthogonal projector onto a linear sublist, with a universal
factorization property for constructing nested spectral filters. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
local notation "M" => Matrix κ κ ℂ
local notation "V" => Matrix Unit κ ℂ
variable (u : τ → κ → ℂ)

omit [Fintype τ] [DecidableEq τ] in
theorem projector (S : Finset τ) :
    ∃ P : M, Pᴴ=P ∧ P*P=P ∧ P.trace.re = dim u S ∧
      (∀ i ∈ S, P *ᵥ u i = u i) ∧ (∀ Q : M, (∀ i ∈ S, Q *ᵥ u i = u i) → Q*P=P) := by
  obtain ⟨K,ha,hi,ht,hk⟩ := GrowthFraction.kernel u S
  let P := 1-K
  have hp : P*P=P := by
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have ht' : RCLike.re P.trace = dim u S := by
    unfold P
    rw [trace_sub,map_sub,trace_one,RCLike.natCast_re,ht]
    ring
  have hu (i) (h : i ∈ S) : P *ᵥ u i = u i := by
    unfold P
    rw [sub_mulVec,one_mulVec,hk i h,sub_zero]
  refine ⟨P,by simp [P,ha],hp,ht',hu,?_⟩
  have he : space u S = LinearMap.range P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,h,rfl⟩
      exact ⟨u i,hu i h⟩
    · rw [trace_rank _ hp,RCLike.natCast_re] at ht'
      exact Nat.cast_le.mp ht'.le
  intro Q hQ
  have hh : space u S ≤ LinearMap.ker (Q.mulVecLin - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact sub_eq_zero.mpr (hQ i h)
  rw [he,Matrix.range_mulVecLin] at hh
  ext i j : 1
  have hv : Q *ᵥ P.col j = P.col j :=
    sub_eq_zero.mp (hh (Submodule.subset_span (Set.mem_range_self j)))
  exact congrFun hv i

def Wire (P : M) (z : V) (a : ℝ) : Prop := z*P=(a:ℂ) • z

omit [DecidableEq κ] in
theorem step (P H : M) (hP : P*P=P) (hH : P*H=H) (hH' : H*P=H)
    (z : V) {a d : ℝ} (hz : Wire ((d:ℂ) • P+H) z a) :
    Wire H (z*P) (a-d) ∧ (z*P=0 → z≠0 → a=0) := by
  unfold Wire at *
  rw [Matrix.mul_add,Matrix.mul_smul] at hz
  have he := congrArg (· * P) hz
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,hP,hH'] at he
  constructor
  · rw [Matrix.mul_assoc,hH,Complex.ofReal_sub,sub_smul]
    exact eq_sub_of_add_eq' he
  intro hp hn
  have h0 : z*H=0 := by rw [← hH,← Matrix.mul_assoc,hp,Matrix.zero_mul]
  rw [hp,h0,smul_zero,zero_add] at hz
  exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_right hn)

def column (x : κ → ℂ) : Matrix κ Unit ℂ := Matrix.of fun i _ => x i

omit [DecidableEq κ] in
theorem detect (P : M) (z : V) (x : κ → ℂ) (hx : P *ᵥ x = x) :
    z * P * column x = z * column x := by
  have he : P*column x = column x := by
    ext i j : 1
    cases j
    exact congrFun hx i
  rw [Matrix.mul_assoc,he]

#print axioms projector
#print axioms step
end
end GrowthTriple
