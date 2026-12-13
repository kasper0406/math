import GrowthTranspose
import GrowthSpectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Partial traces control the partial transpose and the squared witness.
All vector estimates use the squared Euclidean norm `mass`. -/
namespace GrowthWitness
open Matrix Finset GrowthTranspose
open scoped Kronecker ComplexOrder
noncomputable section

variable {I J K L : Type*}

def gram [Fintype K] (F : K → Matrix I J ℂ) : Matrix (I × J) (I × J) ℂ :=
  ∑ k, vecMulVec (fun i : I × J => F k i.1 i.2) (fun j : I × J => star (F k j.1 j.2))

def leftTrace [Fintype J] (G : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i i' => ∑ j, G (i,j) (i',j)

def rightTrace [Fintype I] (G : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  Matrix.of fun j j' => ∑ i, G (i,j) (i,j')

def left (F : K → Matrix I J ℂ) : Matrix (K × J) I ℂ :=
  Matrix.of fun t i => star (F t.1 i t.2)

def right (F : K → Matrix I J ℂ) : Matrix (K × I) J ℂ :=
  Matrix.of fun t j => star (F t.1 t.2 j)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] in
theorem left_gram (F : K → Matrix I J ℂ) :
    (left F)ᴴ * left F = leftTrace (gram F) := by
  ext i j : 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, left, Matrix.of_apply,
    conjTranspose_apply, star_star, leftTrace, gram, Matrix.sum_apply, vecMulVec_apply]
  exact sum_comm

omit [Fintype J] in
theorem right_gram (F : K → Matrix I J ℂ) :
    (right F)ᴴ * right F = rightTrace (gram F) := by
  ext i j : 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, right, Matrix.of_apply,
    conjTranspose_apply, star_star, rightTrace, gram, Matrix.sum_apply, vecMulVec_apply]
  exact sum_comm

theorem mass_nonneg (x : I → ℂ) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem self_dot (x : I → ℂ) : star x ⬝ᵥ x = ↑(mass x) := by
  simp only [dotProduct, Pi.star_apply, mass, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem gram_mass (A : Matrix J I ℂ) (x : I → ℂ) :
    (quad (Aᴴ * A) x).re = mass (A *ᵥ x) := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, self_dot, Complex.ofReal_re]

/-- A permutation between two adjoint rectangular maps preserves the
squared norm bound on their product. -/
theorem swap_bound (A : Matrix J I ℂ) (e : J ≃ J) (c : ℝ)
    (h : ∀ x, mass (A *ᵥ x) ≤ c * mass x) (x : I → ℂ) :
    mass ((Aᴴ * A.submatrix e id) *ᵥ x) ≤ c^2 * mass x := by
  let z := A.submatrix e id *ᵥ x
  let y := Aᴴ *ᵥ z
  have hz : mass z = mass (A *ᵥ x) :=
    Equiv.sum_comp e (fun j => ‖(A *ᵥ x) j‖^2)
  have he : star (A *ᵥ y) ⬝ᵥ z = ↑(mass y) := by
    rw [star_mulVec, ← dotProduct_mulVec]
    exact self_dot y
  have hs := cauchy (A *ᵥ y) z
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, hz] at hs
  have hh : mass y ^ 2 ≤ (c * mass y) * (c * mass x) :=
    hs.trans (mul_le_mul (h y) (h x) (mass_nonneg _) ((mass_nonneg _).trans (h y)))
  rw [← mulVec_mulVec]
  change mass y ≤ _
  rcases (mass_nonneg y).eq_or_lt with hy | hy
  · rw [← hy]
    exact mul_nonneg (sq_nonneg _) (mass_nonneg _)
  · apply le_of_mul_le_mul_left _ hy
    linarith only [hh]

theorem mass_rows (x : I × J → ℂ) :
    mass x = ∑ i, mass (fun j => x (i,j)) := by
  simp only [mass, Fintype.sum_prod_type]

theorem mass_cols (x : I × J → ℂ) :
    mass x = ∑ j, mass (fun i => x (i,j)) := by
  rw [mass_rows]
  exact sum_comm

/-- Tensor products multiply the squared norm bounds. -/
theorem kron_bound (A : Matrix K I ℂ) (B : Matrix L J ℂ) (a b : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x, mass (A *ᵥ x) ≤ a * mass x)
    (hB : ∀ y, mass (B *ᵥ y) ≤ b * mass y) (x : I × J → ℂ) :
    mass ((A ⊗ₖ B) *ᵥ x) ≤ (a*b) * mass x := by
  let z := fun t : I × L => (B *ᵥ (fun j => x (t.1,j))) t.2
  have hz : mass z ≤ b * mass x := by
    rw [mass_rows z, mass_rows x, mul_sum]
    exact sum_le_sum fun i _ => hB (fun j => x (i,j))
  have he (l : L) : (fun k => ((A ⊗ₖ B) *ᵥ x) (k,l)) = A *ᵥ (fun i => z (i,l)) := by
    funext k
    simp only [z, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      mul_sum, mul_assoc]
  apply le_trans (b := a * mass z)
  · rw [mass_cols, mass_cols z, mul_sum]
    apply sum_le_sum
    intro l _
    rw [he]
    exact hA _
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz ha

def swapJ : ((K × J) × J) ≃ ((K × J) × J) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2), fun z => ((z.1.1,z.2),z.1.2),
    fun _ => rfl, fun _ => rfl⟩

def swapK : ((K × J) × K × I) ≃ ((K × J) × K × I) :=
  ⟨fun z => ((z.2.1,z.1.2),z.1.1,z.2.2), fun z => ((z.2.1,z.1.2),z.1.1,z.2.2),
    fun _ => rfl, fun _ => rfl⟩

omit [Fintype I] in
theorem pt_factor [DecidableEq J] (F : K → Matrix I J ℂ) :
    let C := left F ⊗ₖ (1 : Matrix J J ℂ)
    pt (gram F) = Cᴴ * C.submatrix swapJ id := by
  intro C
  ext ⟨i,j⟩ ⟨r,s⟩ : 1
  simp [C, Matrix.mul_apply, pt, gram, Matrix.sum_apply, vecMulVec_apply,
    Fintype.sum_prod_type, left, Matrix.one_apply, swapJ, apply_ite, ite_mul]

theorem witness_factor (F : K → Matrix I J ℂ) :
    let D := left F ⊗ₖ right F
    witness (gram F) = Dᴴ * D.submatrix swapK id := by
  intro D
  ext ⟨i,j⟩ ⟨r,s⟩ : 1
  simp only [witness, pt, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    gram, Matrix.sum_apply, vecMulVec_apply, sum_mul, mul_sum, D, conjTranspose_apply,
    Matrix.submatrix_apply, kronecker_apply, id_eq, swapK, Equiv.coe_fn_mk, left, right,
    star_mul, star_star]

  simp only [← Fintype.sum_prod_type']
  let e : (I × J × K × K) ≃ (K × J × K × I) :=
    ⟨fun z => (z.2.2.2,z.2.1,z.2.2.1,z.1),
     fun z => (z.2.2.2,z.2.1,z.2.2.1,z.1), fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro z
  simp only [e, Equiv.coe_fn_mk]
  ring

/-- One partial trace cap suffices to control the partial transpose. -/
theorem pt_bound (F : K → Matrix I J ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x, (quad (leftTrace (gram F)) x).re ≤ a * mass x)
    (x : I × J → ℂ) : mass (pt (gram F) *ᵥ x) ≤ a^2 * mass x := by
  classical
  have hL : ∀ z, mass (left F *ᵥ z) ≤ a * mass z := by
    intro z
    rw [← gram_mass, left_gram]
    exact hA _
  have hid (z : J → ℂ) : mass ((1 : Matrix J J ℂ) *ᵥ z) ≤ 1 * mass z := by
    rw [one_mulVec, one_mul]
  have hc := kron_bound (left F) 1 a 1 ha hL hid
  simp only [mul_one] at hc
  rw [pt_factor]
  exact swap_bound _ _ _ hc _

/-- Both partial trace caps control the twice-transposed square.
There is no positivity assumption on either transformed matrix. -/
theorem witness_bound (F : K → Matrix I J ℂ) (a b : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x, (quad (leftTrace (gram F)) x).re ≤ a * mass x)
    (hB : ∀ y, (quad (rightTrace (gram F)) y).re ≤ b * mass y)
    (x : I × J → ℂ) :
    mass (witness (gram F) *ᵥ x) ≤ (a*b)^2 * mass x := by
  have hL : ∀ z, mass (left F *ᵥ z) ≤ a * mass z := by
    intro z
    rw [← gram_mass, left_gram]
    exact hA _
  have hR : ∀ z, mass (right F *ᵥ z) ≤ b * mass z := by
    intro z
    rw [← gram_mass, right_gram]
    exact hB _
  rw [witness_factor]
  exact swap_bound _ _ _ (kron_bound _ _ _ _ ha hL hR) _

/-- A columnwise vector bound gives a Frobenius bound after multiplication. -/
theorem mul_frob (A B : Matrix I I ℂ) (c : ℝ)
    (h : ∀ x, mass (A *ᵥ x) ≤ c * mass x) : frobSq (A * B) ≤ c * frobSq B := by
  have hc (X : Matrix I I ℂ) : frobSq X = ∑ i, mass (X.col i) := by
    unfold frobSq mass
    exact sum_comm
  rw [hc, hc, mul_sum]
  exact sum_le_sum fun i _ => h (B.col i)

theorem witness_frob (F : K → Matrix I J ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x, (quad (leftTrace (gram F)) x).re ≤ a * mass x) :
    frobSq (witness (gram F)) ≤ a^2 * frobSq (gram F) := by
  rw [witness, pt_frob]
  simpa only [pt_frob] using mul_frob _ (pt (gram F)) _ (pt_bound F a ha hA)

/-- Every finite positive semidefinite matrix has the required Gram
factorization, with the original product index as the family index. -/
theorem exists_gram (G : Matrix (I × J) (I × J) ℂ) (hG : G.PosSemidef) :
    ∃ F : I × J → Matrix I J ℂ, G = gram F := by
  classical
  obtain ⟨U,hu⟩ := GrowthSpectral.psdFactor hG
  refine ⟨fun t => Matrix.of fun i j => U (i,j) t, ?_⟩
  ext i j : 1
  simp only [hu, gram, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply,
    Matrix.of_apply, Prod.mk.eta, conjTranspose_apply]

/-- Equal-cap form of the estimates for a general positive semidefinite G. -/
theorem estimates (G : Matrix (I × J) (I × J) ℂ) (d : ℝ)
    (hG : G.PosSemidef) (hd : 0 ≤ d)
    (hA : ∀ x, (quad (leftTrace G) x).re ≤ d * mass x)
    (hB : ∀ y, (quad (rightTrace G) y).re ≤ d * mass y) :
    (∀ x, mass (pt G *ᵥ x) ≤ d^2 * mass x) ∧
    (∀ x, mass (witness G *ᵥ x) ≤ d^4 * mass x) ∧
    frobSq (witness G) ≤ d^2 * frobSq G ∧
    (witness G).trace = ↑(frobSq G) ∧ (witness G)ᴴ = witness G := by
  have h : Gᴴ = G := hG.1
  obtain ⟨F,rfl⟩ := exists_gram G hG
  refine ⟨pt_bound F d hd hA, ?_, witness_frob F d hd hA,
    witness_trace _ h, witness_adjoint _ h⟩
  rw [show d^4 = (d*d)^2 by ring]
  exact witness_bound F d d hd hA hB


theorem cap_quad [DecidableEq I] (G : Matrix I I ℂ) (d : ℝ)
    (h : ((d:ℂ) • (1:Matrix I I ℂ)-G).PosSemidef) (x : I → ℂ) :
    (quad G x).re ≤ d * mass x := by
  have he := h.re_dotProduct_nonneg x
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, self_dot, ← Complex.ofReal_mul] at he
  change 0 ≤ (↑(d * mass x) - quad G x).re at he
  rw [Complex.sub_re, Complex.ofReal_re] at he
  exact sub_nonneg.mp he

omit [Fintype I] in
theorem left_psd (G : Matrix (I × J) (I × J) ℂ) (hG : G.PosSemidef) :
    (leftTrace G).PosSemidef := by
  have h : leftTrace G = ∑ j : J, G.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext i j : 1
    simp only [leftTrace, Matrix.of_apply, Matrix.sum_apply, submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => hG.submatrix _

omit [Fintype J] in
theorem right_psd (G : Matrix (I × J) (I × J) ℂ) (hG : G.PosSemidef) :
    (rightTrace G).PosSemidef :=
  left_psd (G.submatrix Prod.swap Prod.swap) (hG.submatrix _)

theorem left_trace (G : Matrix (I × J) (I × J) ℂ) : (leftTrace G).trace = G.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, leftTrace, Matrix.of_apply]

theorem right_trace (G : Matrix (I × J) (I × J) ℂ) : (rightTrace G).trace = G.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, rightTrace, Matrix.of_apply]
  exact sum_comm

private theorem left_expand (G : Matrix (I × J) (I × J) ℂ)
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (hQ : Q * Q = Q) (i j : I) :
    leftTrace ((P ⊗ₖ Q) * G * (P ⊗ₖ Q)) i j =
      ∑ s, ∑ r, ∑ l, ∑ k, P i r * G (r,k) (s,l) * P s j * Q l k := by
  simp only [leftTrace, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, sum_mul]

  conv_rhs => rw [← hQ]
  simp only [Matrix.mul_apply, mul_sum, ← Fintype.sum_prod_type']
  let e : (J × I × J × I × J) ≃ (I × I × J × J × J) :=
    ⟨fun z => (z.2.1, z.2.2.2.1, z.2.2.1, z.2.2.2.2, z.1),
     fun z => (z.2.2.2.2,z.1,z.2.2.1,z.2.1,z.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro z
  simp only [e, Equiv.coe_fn_mk]
  ring

/-- After tracing out the second factor, its orthogonal compression can
only decrease the remaining positive operator. -/
theorem left_compress (G : Matrix (I × J) (I × J) ℂ)
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hG : G.PosSemidef) (hp : Pᴴ=P) (hq : Qᴴ=Q) (hq2 : Q*Q=Q) :
    (P * leftTrace G * P - leftTrace ((P ⊗ₖ Q) * G * (P ⊗ₖ Q))).PosSemidef := by
  classical
  have hc : (1-Q) * (1-Q) = (1-Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hq2, sub_self, sub_zero]
  have hs := hG.mul_mul_conjTranspose_same (P ⊗ₖ (1-Q))
  rw [conjTranspose_kronecker, hp, conjTranspose_sub, conjTranspose_one, hq] at hs
  have he : P * leftTrace G * P - leftTrace ((P ⊗ₖ Q) * G * (P ⊗ₖ Q)) =
      leftTrace ((P ⊗ₖ (1-Q)) * G * (P ⊗ₖ (1-Q))) := by
    rw [sub_eq_iff_eq_add]
    ext i j : 1
    rw [Matrix.add_apply, left_expand _ _ _ hc, left_expand _ _ _ hq2]
    simp only [← sum_add_distrib, ← mul_add, Matrix.sub_apply, sub_add_cancel]
    simp [Matrix.one_apply, mul_ite, Matrix.mul_apply, leftTrace, sum_mul, mul_sum]
  rw [he]
  exact left_psd _ hs

theorem right_compress (G : Matrix (I × J) (I × J) ℂ)
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hG : G.PosSemidef) (hp : Pᴴ=P) (hq : Qᴴ=Q) (hp2 : P*P=P) :
    (Q * rightTrace G * Q - rightTrace ((P ⊗ₖ Q) * G * (P ⊗ₖ Q))).PosSemidef := by
  let e := Equiv.prodComm J I
  have he : Q ⊗ₖ P = (P ⊗ₖ Q).submatrix e e := by
    ext ⟨i,j⟩ ⟨r,s⟩ : 1
    exact mul_comm _ _
  have hs := left_compress (G.submatrix e e) Q P (hG.submatrix e) hq hp hp2
  rw [he, submatrix_mul_equiv, submatrix_mul_equiv] at hs
  exact hs

/-- Caps obtained by spectral clipping can be imposed simultaneously on
both sides of a positive operator. -/
theorem compressed_caps [DecidableEq I] [DecidableEq J]
    (G : Matrix (I × J) (I × J) ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (d : ℝ)
    (hG : G.PosSemidef) (hp : Pᴴ=P) (hq : Qᴴ=Q) (hp2 : P*P=P) (hq2 : Q*Q=Q)
    (hL : ((d:ℂ) • (1:Matrix I I ℂ) - P * leftTrace G * P).PosSemidef)
    (hR : ((d:ℂ) • (1:Matrix J J ℂ) - Q * rightTrace G * Q).PosSemidef) :
    let Z := (P ⊗ₖ Q) * G * (P ⊗ₖ Q)
    Z.PosSemidef ∧
    (∀ x, (quad (leftTrace Z) x).re ≤ d * mass x) ∧
    (∀ y, (quad (rightTrace Z) y).re ≤ d * mass y) := by
  intro Z
  have hs := hG.mul_mul_conjTranspose_same (P ⊗ₖ Q)
  rw [conjTranspose_kronecker, hp, hq] at hs
  have h1 := hL.add (left_compress G P Q hG hp hq hq2)
  have h2 := hR.add (right_compress G P Q hG hp hq hp2)
  rw [sub_add_sub_cancel] at h1 h2
  exact ⟨hs, cap_quad _ _ h1, cap_quad _ _ h2⟩

/-- A single projection for the two legs incident to a site. In the
conjugated slot we use its transpose, equal to its entrywise conjugate. -/
theorem adjacent [DecidableEq I] (G : Matrix (I × J) (I × J) ℂ)
    (H : Matrix (K × I) (K × I) ℂ) (d k : ℝ)
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (ht : G.trace.re + H.trace.re ≤ d*k) :
    ∃ P : Matrix I I ℂ, Pᴴ=P ∧ P*P=P ∧ (1-P).trace.re ≤ k ∧
      ((d:ℂ) • (1:Matrix I I ℂ) - P * leftTrace G * P).PosSemidef ∧
      ((d:ℂ) • (1:Matrix I I ℂ) - Pᵀ * rightTrace H * Pᵀ).PosSemidef := by
  obtain ⟨P,hp,hi,htr,hL,hR⟩ :=
    GrowthSpectral.simultaneous (left_psd G hG) d (right_psd H hH).transpose k hd hk
      (by rw [left_trace, trace_transpose, right_trace]; exact ht)
  refine ⟨P,hp,hi,htr,hL,?_⟩
  have he := hR.transpose
  rw [transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc] at he
  exact he

#print axioms pt_bound
#print axioms witness_bound
#print axioms witness_frob
#print axioms estimates
#print axioms left_compress
#print axioms right_compress
#print axioms compressed_caps
#print axioms adjacent
end
end GrowthWitness
