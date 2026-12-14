import SmithWordCriterion

/-! Free alternating forms may retain arbitrary coefficients on
exceptional slots. Extract a nonzero signed orbit without division by
the size of a permutation group. -/
namespace SmithMixed.Flag.Joint
open Price Finset BlockWord
noncomputable section

variable {K D : Type} [Field K] {n : ℕ} {G : Subgroup (Slots n)} {F : Word n D → K}

/-- Alternation and a free action on the nonzero words. The second
condition keeps its meaning in characteristic two. -/
structure FreeAlternating (G : Subgroup (Slots n)) (F : Word n D → K) : Prop where
  sign : ∀ a ∈ G, ∀ x, F (shift a x) = signed K G a * F x
  free : ∀ x, F x ≠ 0 → ∀ a ∈ G, ∀ b ∈ G, shift a x = shift b x → a = b

def translates (G : Subgroup (Slots n)) (x : Word n D) :=
  {y | ∃ a ∈ G, shift a x = y}

theorem orbit_nonempty (G : Subgroup (Slots n)) (x : Word n D) :
    (translates G x).Nonempty := ⟨x,1,G.one_mem,rfl⟩

def representative (G : Subgroup (Slots n)) (x : Word n D) :=
  (orbit_nonempty G x).choose

theorem same_representative {a : Slots n} (ha : a ∈ G) (x : Word n D) :
    representative G (shift a x) = representative G x := by
  have he : translates G (shift a x) = translates G x := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨a*b,G.mul_mem ha hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨a⁻¹*b,G.mul_mem (G.inv_mem ha) hb,by rw [← shift_mul,mul_inv_cancel_left]⟩
  let R : {S : Set (Word n D) // S.Nonempty} → Word n D := fun S => S.property.choose
  change R ⟨_,orbit_nonempty G (shift a x)⟩ = R ⟨_,orbit_nonempty G x⟩
  exact congrArg R (Subtype.ext he)

variable [Fintype D] [DecidableEq D]

def orbitCoeff (G : Subgroup (Slots n)) (F : Word n D → K) (x : Word n D) :=
  if representative G x = x then F x else 0

omit [Fintype D] in
theorem orbitCoeff_ne {x : Word n D} (h : orbitCoeff G F x ≠ 0) : F x ≠ 0 := by
  by_contra he
  exact h (by simp [orbitCoeff,he])

theorem FreeAlternating.expansion (h : FreeAlternating G F) (y : Word n D) :
    ∑ x, orbitCoeff G F x * alternant K G x y = F y := by
  classical
  simp only [alternant,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  have he (a : Slots n) :
      ∑ x, orbitCoeff G F x * signed K G a * (if shift a y = x then 1 else 0) =
      orbitCoeff G F (shift a y) * signed K G a := by simp
  simp only [he]
  obtain ⟨a,ha,hy⟩ := (show ∃ a ∈ G, shift a y = representative G y from
    (orbit_nonempty G y).choose_spec)
  rw [sum_eq_single a]
  · have hh : representative G (shift a y) = shift a y :=
      (same_representative ha y).trans hy.symm
    rw [orbitCoeff,ite_eq_left hh,h.sign a ha,mul_right_comm]
    have hs : signed K G a * signed K G a = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign a) with hs | hs <;> simp [signed,ha,hs]
    rw [hs,one_mul]
  · intro b _ hne
    by_cases hb : b ∈ G
    · by_cases hf : F y = 0
      · simp [orbitCoeff,h.sign b hb,hf]
      have hh : representative G (shift b y) ≠ shift b y :=
        fun e => hne (h.free y hf b hb a ha (e.symm.trans ((same_representative hb y).trans hy.symm)))
      rw [orbitCoeff,ite_eq_right hh,zero_mul]
    · simp [signed,hb]
  · simp

variable {L E : Type} [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : Word n E → K}

theorem select_orbit (t : Chart E A) (c : Word n E → K)
    (G : L → Subgroup (Slots n)) (F : ∀ l, Word n (A l) → K)
    (h : ∀ l, FreeAlternating (G l) (F l))
    (hpair : pairing (tensorChart n t) c F ≠ 0) :
    ∃ x : ∀ l, Word n (A l),
      pairing (tensorChart n t) c (fun l => alternant K (G l) (x l)) ≠ 0 ∧
      ∀ l, F l (x l) ≠ 0 := by
  classical
  have he : ∑ x : ∀ l, Word n (A l), (∏ l, orbitCoeff (G l) (F l) (x l)) *
      pairing (tensorChart n t) c (fun l => alternant K (G l) (x l)) =
      pairing (tensorChart n t) c F := by
    simp only [pairing,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have hh := Fintype.prod_sum (fun l x => orbitCoeff (G l) (F l) x *
      alternant K (G l) x ((tensorChart n t).ix l e))
    simp only [fun l => (h l).expansion,prod_mul_distrib] at hh
    simp only [mul_left_comm _ (c e),← mul_sum,hh]
  rw [← he] at hpair
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hpair
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hx
  exact ⟨x,hr,fun l => orbitCoeff_ne (prod_ne_zero_iff.mp hl l (mem_univ _))⟩


omit [Fintype D] [DecidableEq D] in
theorem alternating_of_columns
    (hs : ∀ a ∈ G, ∀ x, F (shift a x) = signed K G a * F x)
    (hg : ∀ a ∈ G, ∀ i, Equiv.swap i (a i) ∈ G)
    (hd : ∀ x, F x ≠ 0 → ∀ i j, Equiv.swap i j ∈ G → x i = x j → i = j) :
    FreeAlternating G F := by
  refine ⟨hs,fun x hx a ha b hb he => ?_⟩
  apply Equiv.ext
  intro i
  have hh := hg (b*a⁻¹) (G.mul_mem hb (G.inv_mem ha)) (a i)
  simp only [Equiv.Perm.mul_apply,show a⁻¹ (a i) = i from a.symm_apply_apply i] at hh
  exact hd x hx _ _ hh (congrFun he i)

variable {I : Type} {coeff : I → E → K} {p : ∀ l, Law (A l)}

/-- Auxiliary coordinates may retain arbitrary coefficients, provided
the form alternates freely in the regular slots and its nonzero words
have enough designated cells. -/
def SparseAlternating (t : Chart E A) (coeff : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
    ∃ (j : Word n I) (G : L → Subgroup (Slots n)) (F : ∀ l, Word n (A l) → K),
      pairing (tensorChart n t) (tensorCoeff n coeff j) F ≠ 0 ∧
      (∀ l, FreeAlternating (G l) (F l)) ∧ ∀ l x, F l x ≠ 0 →
        ∃ u : ℕ, B*(u+1) ≤ n ∧ Diagram (p l) u x (G l)

theorem SparseAlternating.columns (h : SparseAlternating t coeff p) :
    SparseColumns t coeff p := by
  intro B
  obtain ⟨m,hm,j,H,F,hf,hH,hD⟩ := h B
  obtain ⟨x,hx,he⟩ := select_orbit _ _ H F hH hf
  exact ⟨m,hm,j,H,x,hx,fun l => hD l _ (he l)⟩

def RationalFree (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → SparseAlternating t c p

theorem RationalFree.sparse (h : RationalFree K L) : RationalSparse K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).columns

theorem RationalFree.detection (h : RationalFree K L) : RationalDetection K L :=
  h.sparse.detection

#print axioms FreeAlternating.expansion
#print axioms select_orbit
#print axioms alternating_of_columns
#print axioms RationalFree.sparse
#print axioms RationalFree.detection
end
end SmithMixed.Flag.Joint
