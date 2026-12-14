import SmithTensorProduct

/-! Signed column sums and triangular leading words give one-factor
witnesses, in all characteristics. The proof never divides by factorials.
The word pattern is finite combinatorial data, separate from the field. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] {n m : ℕ}

open scoped Classical in
def signed (K : Type) [Field K] (G : Subgroup (Slots n)) (a : Slots n) : K :=
  if a ∈ G then ((Equiv.Perm.sign a : ℤ) : K) else 0

def alternant (K : Type) [Field K] (G : Subgroup (Slots n)) (x y : Word n D) : K :=
  ∑ a : Slots n, signed K G a * (if shift a y = x then 1 else 0)

omit [DecidableEq D] in
theorem shift_mul (a b : Slots n) (x : Word n D) :
    shift (a * b) x = shift b (shift a x) := rfl

omit [DecidableEq D] in
theorem shift_right (a b : Slots n) (x y : Word n D) :
    shift (a * b) y = shift b x ↔ shift a y = x := by
  rw [shift_mul]
  exact (shift b).injective.eq_iff

theorem signed_mul {G : Subgroup (Slots n)} (a : Slots n) {b : Slots n} (hb : b ∈ G) :
    signed K G (a*b) = signed K G a * signed K G b := by
  classical
  by_cases ha : a ∈ G
  · simp [signed,ha,hb,G.mul_mem ha hb,map_mul]
  · have hh : a*b ∉ G := fun h => ha (by simpa using G.mul_mem h (G.inv_mem hb))
    simp [signed,ha,hh]

theorem alternant_shift {G : Subgroup (Slots n)} {b : Slots n} (hb : b ∈ G)
    (x y : Word n D) :
    alternant K G (shift b x) y = signed K G b * alternant K G x y := by
  unfold alternant
  rw [← Equiv.sum_comp (Equiv.mulRight b),Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_mulRight,signed_mul a hb,shift_right]
  ring

/-- Pair opposite permutations explicitly, including in characteristic two. -/
theorem alternant_killed {G : Subgroup (Slots n)} {b : Slots n}
    (hb : b ∈ G) (ho : Equiv.Perm.sign b = -1) (hi : b * b = 1)
    {x : Word n D} (hx : shift b x = x) (y : Word n D) :
    alternant K G x y = 0 := by
  have hn : b ≠ 1 := by
    intro he
    rw [he,map_one] at ho
    have hh := congrArg (fun u : ℤˣ => (u : ℤ)) ho
    norm_num at hh
  have he (a : Slots n) : shift (a*b) y = x ↔ shift a y = x := by
    exact (show shift (a*b) y = x ↔ shift (a*b) y = shift b x by rw [hx]).trans
      (shift_right a b x y)
  exact sum_involution (fun a _ => a*b)
    (fun a _ => by
      have hh : signed K G b = -1 := by simp [signed,hb,ho]
      simp only [signed_mul a hb,hh,he a]; ring)
    (fun a _ _ h => hn (mul_left_cancel (show a*b = a*1 by simpa using h)))
    (fun _ _ => mem_univ _) (fun _ _ => by simp [mul_assoc,hi])

/-- Relative leading words either lie in the same column orbit above
the diagonal, or have a repeated letter in a column witnessed by an odd
involution. Both alternatives are independent of the coefficient field. -/
def LeadingWords (G : Subgroup (Slots n)) (x : Word n D) (τ : Fin m → Slots n) :=
  ∀ i j, let y := shift (τ i * (τ j)⁻¹) x
         (i ≤ j ∧ ∃ g ∈ G, y = shift g x) ∨
         ∃ b ∈ G, Equiv.Perm.sign b = -1 ∧ b*b = 1 ∧ shift b y = y

theorem LeadingWords.coefficients {G : Subgroup (Slots n)} {x : Word n D}
    {τ : Fin m → Slots n} (h : LeadingWords G x τ) :
    ∃ U : Matrix (Fin m) (Fin m) K, U.det ≠ 0 ∧
      ∀ i j y, alternant K G (shift (τ i * (τ j)⁻¹) x) y =
        U i j * alternant K G x y := by
  classical
  have hh (i j : Fin m) : ∃ a : K, (i = j → a = 1) ∧ (j < i → a = 0) ∧
      ∀ y, alternant K G (shift (τ i * (τ j)⁻¹) x) y = a * alternant K G x y := by
    by_cases he : i = j
    · subst j
      refine ⟨1,fun _ => rfl,fun h => (lt_irrefl _ h).elim,fun y => ?_⟩
      rw [mul_inv_cancel,one_mul]; rfl
    rcases h i j with ⟨hle,g,hg,hx⟩ | ⟨b,hb,ho,hi,hx⟩
    · exact ⟨signed K G g,fun e => (he e).elim,fun h => (h.not_ge hle).elim,
        fun y => by rw [hx]; exact alternant_shift hg x y⟩
    · exact ⟨0,fun e => (he e).elim,fun _ => rfl,
        fun y => by rw [zero_mul]; exact alternant_killed hb ho hi hx y⟩
  choose U hu hv hw using hh
  refine ⟨Matrix.of U,?_,hw⟩
  have ht : (Matrix.of U).IsUpperTriangular := fun i j h => hv i j h
  rw [det_of_isUpperTriangular ht]
  simp [fun i => hu i i rfl]

theorem row_sum (G : Subgroup (Slots n)) (τ υ : Slots n) (x y : Word n D) :
    (∑ a : Slots n, signed K G (a * υ⁻¹) * (if shift a y = shift τ x then 1 else 0)) =
      alternant K G (shift (τ * υ⁻¹) x) y := by
  rw [← Equiv.sum_comp (Equiv.mulRight υ)]
  refine sum_congr rfl fun a _ => ?_
  have he : shift (a * υ) y = shift τ x ↔ shift a y = shift (τ * υ⁻¹) x := by
    simpa only [← shift_mul,inv_mul_cancel_right] using
      (shift_right a υ (shift (τ * υ⁻¹) x) y)
  simp only [Equiv.coe_mulRight,mul_inv_cancel_right,he]

variable [Fintype D]

theorem LeadingWords.witness {G : Subgroup (Slots n)} {x : Word n D}
    {τ : Fin m → Slots n} (h : LeadingWords G x τ) (q : Law D) (K : Type) [Field K]
    {r : ℝ} (hr : r ≤ (m : ℝ) * (words n q).w x) :
    Witness (words n q) (alternant K G x) shift r := by
  obtain ⟨U,hu,hU⟩ := h.coefficients (K := K)
  let B : Matrix (Fin m) (Word n D) K := Matrix.of fun i y =>
    ∑ k, U⁻¹ i k * (if y = shift (τ k) x then 1 else 0)
  let T : Matrix (Fin m) (Slots n) K := Matrix.of fun j a => signed K G (a * (τ j)⁻¹)
  refine ⟨Fin m,inferInstance,inferInstance,(words n q).w x,B,T,(words n q).nn x,
    by simpa using hr,?_,?_⟩
  · intro i y hy
    simp only [B,of_apply] at hy
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hy
    by_cases he : y = shift (τ k) x
    · rw [he]
      exact (Equiv.prod_comp (τ k) (fun i => q.w (x i))).symm.le
    · exact (hk (by simp [he])).elim
  · intro i j y
    simp only [B,T,of_apply,Finset.mul_sum,mul_left_comm (signed K G _) (U⁻¹ i _)]
    rw [sum_comm]
    simp only [← Finset.mul_sum,row_sum,hU]
    simp only [← mul_assoc,← Finset.sum_mul,← Matrix.mul_apply,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu)]
    rw [Matrix.one_apply]
    split <;> simp



variable {L E I : Type} [Fintype L] [DecidableEq L] [Fintype E] {A : L → Type}
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

/-- In this stronger input the only field-dependent requirement inside
the conclusion is a nonzero signed evaluation on one tensor power. -/
def SignedDetection (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n : ℕ in Filter.atTop, d ∣ n →
    ∃ (j : Word n I) (G : L → Subgroup (Slots n)) (x : ∀ l, Word n (A l)),
      pairing (tensorChart n t) (tensorCoeff n c j)
        (fun l => alternant K (G l) (x l)) ≠ 0 ∧
      ∀ l, ∃ (m : ℕ) (τ : Fin m → Slots n), LeadingWords (G l) (x l) τ ∧
        r^n ≤ (m : ℝ) * (words n (p l)).w (x l)

omit [DecidableEq L] in
theorem SignedDetection.detection (h : SignedDetection t c p) : Detection t c p := by
  obtain ⟨d,hd,hh⟩ := h
  refine ⟨d,hd,fun r hr hr' => ?_⟩
  filter_upwards [hh r hr hr'] with n hn hdiv
  obtain ⟨j,G,x,hx,he⟩ := hn hdiv
  refine ⟨j,_,hx,fun l => ?_⟩
  obtain ⟨m,τ,ht,hu⟩ := he l
  exact ht.witness (p l) K hu

def RationalAlternants (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → SignedDetection t c p

theorem RationalAlternants.detection (h : RationalAlternants K L) : RationalDetection K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).detection

#print axioms alternant_killed
#print axioms LeadingWords.coefficients
#print axioms LeadingWords.witness
#print axioms SignedDetection.detection
#print axioms RationalAlternants.detection
end
end SmithMixed.Flag.Joint
