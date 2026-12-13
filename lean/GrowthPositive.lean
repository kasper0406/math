import GrowthDecompose

/-! Equal positive traces with a single allowed nonzero cyclic eigenvalue. -/
namespace GrowthPositive
open Matrix GrowthExact Finset
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- At nonzero h the powers eventually rescale by h and the trace
fixes the multiplicity of the surviving eigenvalue. -/
def Settles (h : 𝕜) (D : Matrix ι ι 𝕜) : Prop :=
  D.trace = h ∧ ∃ k : ℕ, D^(k+1) = h • D^k

theorem transpose_settles (h : 𝕜) (D : Matrix ι ι 𝕜) (hd : Settles h D) :
    Settles h Dᵀ := by
  obtain ⟨ht,k,hk⟩ := hd
  refine ⟨by rw [trace_transpose, ht], k, ?_⟩
  rw [← transpose_pow, ← transpose_pow, hk, transpose_smul]

private theorem recurrence (N D : Matrix ι ι 𝕜) (h : 𝕜)
    (hn : IsNilpotent N) (he : (D - h • (1:Matrix ι ι 𝕜)) * D = N * (D - h • 1)) :
    ∃ k : ℕ, D^(k+1) = h • D^k := by
  let L := D - h • (1:Matrix ι ι 𝕜)
  have ht (k : ℕ) : L * D^k = N^k * L := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, show L*D = N*L from he,
        ← Matrix.mul_assoc, ← pow_succ]
  obtain ⟨k,hk⟩ := hn
  have hh := ht k
  unfold L at hh
  rw [hk, Matrix.zero_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    ← pow_succ', sub_eq_zero] at hh
  exact ⟨k,hh⟩

/-- The diagonal entry h is placed at a minimal level. The strict
part is nilpotent and the distinguished row of that part vanishes. -/
theorem triangular (p : ι) (h : 𝕜) (N : Matrix ι ι 𝕜) (d : ι → ℕ)
    (hp : d p = 0) (hn : ∀ i j, d i ≤ d j → N i j = 0) :
    Settles h (N + h • Matrix.single p p 1) := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  have hn' := GrowthDecompose.level_nil N d hn
  have hm : e * N = 0 := by
    ext i j : 1
    unfold e
    by_cases hi : i = p
    · subst i
      rw [single_mul_apply_same, hn p j (by rw [hp]; exact Nat.zero_le _), mul_zero,
        Matrix.zero_apply]
    · exact single_mul_apply_of_ne _ _ _ _ _ hi _
  have he : e * e = e := by
    unfold e
    rw [single_mul_single_same,one_mul]
  change Settles h (N + h • e)
  constructor
  · rw [trace_add, (Matrix.isNilpotent_trace_of_isNilpotent hn').eq_zero,
      trace_smul, show e = Matrix.single p p 1 from rfl, trace_single_eq_same,
      smul_eq_mul, mul_one, zero_add]
  · apply recurrence N _ _ hn'
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_add e, hm, zero_add, Matrix.mul_smul, he, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, smul_add]
    abel

/-- A trace 3h matrix splits into three trace h matrices, each of
whose sufficiently high powers advances by multiplication by h. -/
theorem equal_split (p : ι) (h : 𝕜) (A : Matrix ι ι 𝕜) (ht : A.trace = 3*h) :
    ∃ B C D : Matrix ι ι 𝕜, Settles h B ∧ Settles h C ∧ Settles h D ∧ B+C+D=A := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  let M := A - (2*h) • e
  have hm : M.trace = h := by
    rw [show M = A - (2*h) • e from rfl, trace_sub, ht, trace_smul,
      show e = Matrix.single p p 1 from rfl, trace_single_eq_same, smul_eq_mul]
    ring
  let d := fun i => if i = p then 0 else (Fintype.equivFin ι i).val + 1
  have hd : Function.Injective d := by
    intro i j he
    unfold d at he
    split at he <;> split at he
    · exact by subst_vars; rfl
    · omega
    · omega
    · exact (Fintype.equivFin ι).injective (Fin.ext (Nat.succ.inj he))
  have hp : d p = 0 := by simp [d]
  let B : Matrix ι ι 𝕜 := Matrix.of fun _ j => M j j
  let C : Matrix ι ι 𝕜 := Matrix.of fun i j => if d j < d i then M i j - M j j else 0
  let D : Matrix ι ι 𝕜 := Matrix.of fun i j => if d i < d j then M i j - M j j else 0
  have hb : Settles h B := by
    refine ⟨hm, 1, ?_⟩
    rw [pow_one, show 1+1 = (2:ℕ) from rfl, sq]
    ext i j : 1
    change ∑ k, M k k * M j j = h * M j j
    rw [← sum_mul, show ∑ k, M k k = h from hm]
  have hc : Settles h (C + h • e) :=
    triangular p h C d hp fun _ _ hij => ite_eq_right (not_lt.mpr hij)
  have he : Settles h (D + h • e) := by
    have hu := triangular p h Dᵀ d hp (fun _ _ hij => ite_eq_right (not_lt.mpr hij))
    have hv := transpose_settles h _ hu
    rwa [transpose_add, transpose_transpose, transpose_smul, transpose_single] at hv
  have hs : B+C+D=M := by
    ext i j : 1
    simp only [B,C,D, Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy (d i) (d j) with hl | he | hr
    · rw [ite_eq_right (not_lt.mpr hl.le), ite_eq_left hl]
      ring
    · simp [hd he]
    · rw [ite_eq_left hr, ite_eq_right (not_lt.mpr hr.le)]
      ring
  refine ⟨B,C+h • e,D+h • e,hb,hc,he,?_⟩
  calc
    _ = (B+C+D) + ((h+h) • e) := by rw [add_smul]; abel
    _ = A := by rw [hs, ← two_mul, show M = A-(2*h) • e from rfl, sub_add_cancel]

theorem pullback (p : ι) (h : 𝕜) (A D : Matrix ι ι 𝕜) (hD : IsUnit D)
    (ht : (A*D).trace = 3*h) :
    ∃ B C F : Matrix ι ι 𝕜, Settles h (B*D) ∧ Settles h (C*D) ∧
      Settles h (F*D) ∧ B+C+F=A := by
  obtain ⟨B,C,F,hb,hc,hf,hs⟩ := equal_split p h (A*D) ht
  obtain ⟨u,rfl⟩ := hD
  refine ⟨B * u.inv, C * u.inv, F * u.inv, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hb
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hc
  · simpa only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one] using hf
  · rw [← Matrix.add_mul, ← Matrix.add_mul, hs, Matrix.mul_assoc, u.val_inv, Matrix.mul_one]

theorem single_settles (p : ι) (h : 𝕜) (D : Matrix ι ι 𝕜) (ht : D p p = h) :
    Settles h (Matrix.single p p 1 * D) := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  have he : e * D * e = h • e := by
    ext i j : 1
    unfold e
    by_cases hj : j = p
    · subst j
      rw [mul_single_apply_same]
      by_cases hi : i = p
      · subst i
        rw [single_mul_apply_same, ht]
        simp
      · rw [single_mul_apply_of_ne _ _ _ _ _ hi]
        simp [Ne.symm hi]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hj]
      simp [Ne.symm hj]
  refine ⟨by rw [trace_single_mul, smul_eq_mul, one_mul, ht], 1, ?_⟩
  rw [pow_one, show 1+1 = (2:ℕ) from rfl, sq, ← Matrix.mul_assoc, he, Matrix.smul_mul]

/-- Route an arbitrary trace t into five copies of h and a correction
(t−5h) times the same fixed tensor for every input row. -/
theorem row (p : ι) (h : 𝕜) (A B C : Matrix ι ι 𝕜)
    (hu : IsUnit (B*C)) (hb : (B*C) p p ≠ 0) (hc : C p p ≠ 0) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    let t := (A * (B*C)).trace
    ∃ X Y Z : Fin 5 → Matrix ι ι 𝕜,
      (∀ i, Settles h (X i * (Y i * Z i))) ∧
      (∑ i, term (X i) (Y i) (Z i)) + (t-5*h) • term e e e = term A B C := by
  intro e t
  let a := (t-3*h) / (B*C) p p
  let b := (t-4*h) / C p p
  have ha : a * (B*C) p p = t-3*h := div_mul_cancel₀ _ hb
  have hb' : b * C p p = t-4*h := div_mul_cancel₀ _ hc
  have ht : ((A-a • e) * (B*C)).trace = 3*h := by
    rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul,
      show e = Matrix.single p p 1 from rfl, trace_single_mul, smul_eq_mul,
      one_mul, ha]
    exact sub_sub_cancel t _
  obtain ⟨L,M,N,hL,hM,hN,hS⟩ := pullback p h _ _ hu ht
  have h2 : Settles h (e * ((a • B - b • e) * C)) := by
    apply single_settles p
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ha,
      show e = Matrix.single p p 1 from rfl, single_mul_apply_same, one_mul, hb']
    ring
  have h3 : Settles h (e * (e * (b • C - (t-5*h) • e))) := by
    apply single_settles p
    rw [show e = Matrix.single p p 1 from rfl, single_mul_apply_same, one_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb']
    simp only [Matrix.single_apply, and_self, ite_true, mul_one]
    ring
  refine ⟨![L,M,N,e,e], ![B,B,B,a • B - b • e,e], ![C,C,C,C,b • C - (t-5*h) • e], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hL
    · exact hM
    · exact hN
    · exact h2
    · exact h3
  · rw [Fin.sum_univ_five]
    change term L B C + term M B C + term N B C + term e (a • B - b • e) C +
      term e e (b • C - (t-5*h) • e) + (t-5*h) • term e e e = term A B C
    ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    have he := congrArg (fun D => D i m) hS
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, term_apply] at he ⊢
    linear_combination B j n * C k l * he

theorem one_term (p : ι) (h : 𝕜) (A B C : Matrix ι ι 𝕜) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    ∃ X Y Z : Bool × Bool × Fin 5 → Matrix ι ι 𝕜,
      (∀ i, Settles h (X i * (Y i * Z i))) ∧
      (∑ i, term (X i) (Y i) (Z i)) +
        ((term A B C).trace - 20*h) • term e e e = term A B C := by
  intro e
  obtain ⟨C',hC,hc⟩ := GrowthDecompose.split_unit p C 1 (by simp)
  have hc' (i) : C' i p p ≠ 0 := by simpa only [Matrix.mul_one] using (hc i).2
  choose B' hB hb using fun i => GrowthDecompose.split_unit p B (C' i) (hc' i)
  choose X Y Z hN hE using fun i j =>
    row p h A (B' i j) (C' i) (((hb i j).1).mul (hc i).1) (hb i j).2 (hc' i)
  have hs : ∑ i, ∑ j, term A (B' i j) (C' i) = term A B C := by
    have hh (i : Bool) : ∑ j, term A (B' i j) (C' i) = term A B (C' i) := by
      rw [Fintype.sum_bool]
      conv_rhs => rw [← hB i]
      ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
      simp only [Matrix.add_apply, term_apply, add_mul, mul_add]
    simp only [hh, Fintype.sum_bool]
    conv_rhs => rw [← hC]
    ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    simp only [Matrix.add_apply, term_apply, mul_add]
  have ht : ∑ i, ∑ j, ((A * (B' i j * C' i)).trace - 5*h) = (term A B C).trace - 20*h := by
    rw [← hs]
    simp only [Fintype.sum_bool, trace_add, term_trace]
    ring
  refine ⟨fun i => X i.1 i.2.1 i.2.2, fun i => Y i.1 i.2.1 i.2.2,
    fun i => Z i.1 i.2.1 i.2.2, fun i => hN i.1 i.2.1 i.2.2, ?_⟩
  simp only [Fintype.sum_prod_type, ← ht, Finset.sum_smul, ← sum_add_distrib]
  exact Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => hE i j) hs

/-- Uniformization with exactly 20R products. All corrections cancel
because the sum of the original cyclic traces is n³. -/
theorem formula (p : ι) (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (h : 𝕜) (hh : (20 * (Fintype.card τ : 𝕜))*h = (Fintype.card ι : 𝕜)^3) :
    ∃ X Y Z : τ × Bool × Bool × Fin 5 → Matrix ι ι 𝕜,
      (∀ t, Settles h (X t * (Y t * Z t))) ∧
      (∑ t, term (X t) (Y t) (Z t)) = 1 := by
  let e : Matrix ι ι 𝕜 := Matrix.single p p 1
  choose X Y Z hN hE using fun t => one_term p h (A t) (B t) (C t)
  have ht : ∑ t, ((term (A t) (B t) (C t)).trace - 20*h) = 0 := by
    rw [sum_sub_distrib, ← trace_sum, hid, trace_one, Fintype.card_prod, Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul]
    linear_combination -hh
  refine ⟨fun t => X t.1 t.2, fun t => Y t.1 t.2, fun t => Z t.1 t.2,
    fun t => hN t.1 t.2, ?_⟩
  have he : ∑ t, ((∑ i, term (X t i) (Y t i) (Z t i)) +
      ((term (A t) (B t) (C t)).trace - 20*h) • term e e e) = 1 :=
    Eq.trans (sum_congr rfl fun t _ => hE t) hid
  rw [sum_add_distrib, ← Finset.sum_smul, ht, zero_smul, add_zero] at he
  rw [Fintype.sum_prod_type]
  exact he

#print axioms triangular
#print axioms equal_split
#print axioms row
#print axioms one_term
#print axioms formula
end
end GrowthPositive
