import GrowthDualObstruction

/-! An explicit diagonal sector where one coordinate of the filtered
response stays large. All signs and weights below are real. -/
namespace GrowthDual.Signs
open Matrix Finset GrowthSpectral
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Rows (ι : Type*) := Option ι × Option ι × Option ι
abbrev Labels (ι : Type*) := Option (ι × Bool × Bool)

def D (i : Option ι) (z : Rows ι) : ℝ := if z = (i,i,i) then 1 else 0

def T (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (Rows ι) Unit ℝ :=
  Matrix.of fun z _ => ∑ i : Option ι, D i z

def q : ℝ := Real.sqrt 2 / 4

theorem q_sq : 8*q^2 = 1 := by
  rw [q,div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def sign (a : Bool) : ℝ := if a then 1 else -1

def factor (i : ι) (s : ℝ) (j : Option ι) : ℝ :=
  (if j=none then 1 else 0) + s * (if j=some i then 1 else 0)

def X (ι : Type*) [DecidableEq ι] : Matrix (Rows ι) (Labels ι) ℝ :=
  Matrix.of fun z t => match t with
    | none => -D none z
    | some (i,a,b) => q * factor i (sign a) z.1 * factor i (sign b) z.2.1 *
        factor i (sign a * sign b) z.2.2

def w (ι : Type*) [Fintype ι] : Matrix (Labels ι) Unit ℝ :=
  Matrix.of fun t _ => match t with
    | none => (Fintype.card ι : ℝ) - 1
    | some _ => 2*q

omit [Fintype ι] in
theorem orbit (i : ι) (z : Rows ι) :
    ∑ a : Bool, ∑ b : Bool, X ι z (some (i,a,b)) * (2*q) =
      D none z + D (some i) z := by
  rcases z with ⟨j,k,l⟩
  have he (m : Option ι) : D m (j,k,l) =
      (if j=m then (1:ℝ) else 0)*(if k=m then 1 else 0)*(if l=m then 1 else 0) := by
    by_cases hj : j=m <;> by_cases hk : k=m <;> by_cases hl : l=m <;> simp [D,hj,hk,hl]
  simp only [Fintype.sum_bool, X, Matrix.of_apply, factor, sign, Bool.false_eq_true,
    ite_false, ite_true, he]
  generalize (if j = none then (1:ℝ) else 0) = a
  generalize (if k = none then (1:ℝ) else 0) = b
  generalize (if l = none then (1:ℝ) else 0) = c
  generalize (if j = some i then (1:ℝ) else 0) = d
  generalize (if k = some i then (1:ℝ) else 0) = e
  generalize (if l = some i then (1:ℝ) else 0) = f
  linear_combination (a*b*c+d*e*f) * q_sq

theorem exact_diagonal : X ι * w ι = T ι := by
  ext z t
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [w,Matrix.of_apply,Fintype.sum_prod_type,orbit,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,T,Fintype.sum_option]
  change -D none z * _ + _ = _
  ring

def G (ι : Type*) [Fintype ι] [DecidableEq ι] := (X ι)ᴴ * X ι
def b (ι : Type*) [Fintype ι] [DecidableEq ι] := (X ι)ᴴ * T ι
def e (ι : Type*) [DecidableEq ι] : Matrix (Labels ι) Unit ℝ := basisLabel none

theorem gram_e (t : Labels ι) (u : Unit) :
    (G ι * e ι) t u = -X ι (none,none,none) t := by
  have he (z : Rows ι) : (X ι * e ι) z u = -D none z := by
    simp [e,basisLabel,Matrix.mul_apply,mul_ite,X]
  rw [G,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [he,conjTranspose_apply,star_trivial,D]
  simp [mul_ite]

theorem response (t : Labels ι) (u : Unit) :
    b ι t u = ∑ i : Option ι, X ι (i,i,i) t := by
  rw [b,Matrix.mul_apply]
  simp only [T,Matrix.of_apply,Finset.mul_sum,conjTranspose_apply,star_trivial]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [D,mul_ite]

theorem b_zero : b ι none () = -1 := by
  rw [response,Fintype.sum_option]
  simp [X,D]

theorem w_formula :
    w ι = ((Fintype.card ι : ℝ)+1) • e ι - (2 : ℝ) • (G ι * e ι) := by
  ext t u
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,gram_e]
  cases t with
  | none => simp [w,e,basisLabel,X,D]; ring
  | some t =>
    obtain ⟨i,a,b⟩ := t
    simp [w,e,basisLabel,X,factor]

theorem b_formula : b ι = e ι - (2 : ℝ) • (G ι * e ι) := by
  ext t u
  rw [Matrix.sub_apply,Matrix.smul_apply,gram_e,response,Fintype.sum_option]
  cases t with
  | none => simp [e,basisLabel,X,D]; ring
  | some t =>
    obtain ⟨i,a,b⟩ := t
    rw [sum_eq_single i]
    · cases a <;> cases b <;> simp [e,basisLabel,X,factor,sign] <;> ring
    · intro j _ hj
      simp [X,factor,hj]
    · simp

theorem recurrence :
    G ι * (G ι * e ι) = (((Fintype.card ι : ℝ)+3)/2) • (G ι * e ι) -
      (1/2 : ℝ) • e ι := by
  have he : G ι * w ι = b ι := by rw [G,Matrix.mul_assoc,exact_diagonal,b]
  rw [w_formula, Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,b_formula] at he
  ext i t
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he ⊢
  have h := congrArg (fun M => M i t) he
  simp only [Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul] at h
  linarith only [h]

theorem gram_b : (G ι * b ι) none () = -((Fintype.card ι : ℝ)+1) := by
  rw [b_formula,Matrix.mul_sub, Matrix.mul_smul,recurrence]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,gram_e]
  simp [e,basisLabel,X,D]
  ring

/-- On this exact diagonal sector the distinguished signed correlation
is at least 1/2 for every cutoff between 1/r and 1. -/
theorem spike (s : ℝ) (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hs : 1/(Fintype.card ι : ℝ) ≤ s) (hs' : s ≤ 1) :
    1/2 ≤ (small (X ι) s * b ι) none () := by
  have hz : (G ι).PosSemidef := posSemidef_conjTranspose_mul_self _
  apply peak_obstruction hz _ s hr hs hs' none (b ι)
  · exact recurrence
  · exact b_zero
  · exact gram_b

omit [DecidableEq ι] in
theorem nonnegative (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Labels ι) :
    0 ≤ w ι t () := by
  cases t with
  | none => change 0 ≤ (Fintype.card ι : ℝ)-1; linarith
  | some t => change 0 ≤ 2*q; unfold q; positivity

theorem factor_norm (i : ι) (s : ℝ) (hs : s^2=1) :
    ∑ j : Option ι, (factor i s j)^2 = 2 := by
  rw [Fintype.sum_option,sum_eq_single i]
  · simp [factor,hs]
    norm_num
  · intro j _ hj
    simp [factor,hj]
  · simp

theorem column_norm (t : Labels ι) : ∑ z, (X ι z t)^2 = 1 := by
  cases t with
  | none =>
    rw [sum_eq_single (none,none,none)]
    · simp [X,D]
    · intro z _ hz
      simp [X,D,hz]
    · simp
  | some t =>
    obtain ⟨i,a,b⟩ := t
    have ha : sign a ^ 2 = 1 := by cases a <;> simp [sign]
    have hb : sign b ^ 2 = 1 := by cases b <;> simp [sign]
    have hc : (sign a*sign b)^2 = 1 := by rw [mul_pow,ha,hb,one_mul]
    rw [show (∑ z, X ι z (some (i,a,b)) ^ 2) =
      q^2 * (∑ j, factor i (sign a) j ^ 2) * (∑ j, factor i (sign b) j ^ 2) *
        (∑ j, factor i (sign a*sign b) j ^ 2) from ?_]
    · rw [factor_norm i _ ha,factor_norm i _ hb,factor_norm i _ hc]
      linarith only [q_sq]
    · simp only [Rows, Fintype.sum_prod_type, X, Matrix.of_apply, mul_pow]
      simp only [← Finset.mul_sum,← Finset.sum_mul]

/-- An orthogonal extension preserves the obstruction. E embeds the
sign-sector labels, and its range is invariant under the larger Gram
matrix. The remaining labels and their responses are arbitrary. -/
theorem extension {τ : Type*} [Fintype τ] [DecidableEq τ]
    (H : Matrix τ τ ℝ) (hh : H.PosSemidef) (z : Matrix τ Unit ℝ)
    (E : Matrix τ (Labels ι) ℝ) (j : τ)
    (he : E * e ι = basisLabel j)
    (hH : H * E = E * G ι) (hz : Eᴴ * z = b ι)
    (s : ℝ) (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hs : 1/(Fintype.card ι : ℝ) ≤ s) (hs' : s ≤ 1) :
    1/2 ≤ (low hh s * z) j () := by
  have adj : Eᴴ * H = G ι * Eᴴ := by
    have h := congrArg Matrix.conjTranspose hH
    have hg : (G ι).PosSemidef := posSemidef_conjTranspose_mul_self _
    rwa [conjTranspose_mul,hh.isHermitian.eq, conjTranspose_mul,hg.isHermitian.eq] at h
  have hc (v : Matrix τ Unit ℝ) : v j () = (Eᴴ*v) none () := by
    have hu := congrArg (fun M => (Mᴴ*v) () ()) he
    rw [conjTranspose_mul,Matrix.mul_assoc] at hu
    simpa [e,basisLabel,Matrix.mul_apply,ite_mul] using hu.symm
  apply peak_obstruction hh _ s hr hs hs' j z
  · rw [← he, ← Matrix.mul_assoc H E,hH,Matrix.mul_assoc E,
      ← Matrix.mul_assoc H E,hH,Matrix.mul_assoc E, recurrence, Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_smul]
    rfl
  · rw [hc z,hz,b_zero]; rfl
  · rw [hc (H*z),← Matrix.mul_assoc,adj,Matrix.mul_assoc,hz,gram_b]; rfl

#print axioms exact_diagonal
#print axioms column_norm
#print axioms nonnegative
#print axioms spike
#print axioms extension
end
end GrowthDual.Signs
