import SmithWitnessJoint

/-! Reduction from nonzero joint evaluations with extra slots and
two-letter relations to the one-family criterion. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {n : ℕ} {a : L → ℕ} {f w : ∀ l, A l → ℕ}

abbrev Extended (n : ℕ) (a : L → ℕ) (A : L → Type) := Grid (fun l => n+a l) A

/-- Auxiliary words are included in the relation system before their
evaluation at coordinate vectors. -/
def evaluate (t : Chart E A) (c : I → E → K) (j : Word n I) (u : Grid a A)
    (F : Extended n a A → K) :=
  ∑ e, tensorCoeff n c j e *
    F (fun l => Fin.append ((tensorChart n t).ix l e) (u l))

def Window (p : ∀ l, Law (A l)) (B n : ℕ) (a : L → ℕ) (f w : ∀ l, A l → ℕ) :=
  (∀ l, Function.Injective (f l)) ∧ ∀ l, ∃ t : ℕ, B*(t+a l+1) ≤ n ∧
    ∀ i, n * (p l).w i ≤ (w l i : ℝ) + t

def Hit (t : Chart E A) (c : I → E → K) (j : Word n I) (u : Grid a A)
    (f w : ∀ l, A l → ℕ) :=
  ∃ F, JointRelations f w F ∧ evaluate t c j u F ≠ 0

def SparseHit (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ (a : L → ℕ) (f w : ∀ l, A l → ℕ)
    (j : Word n I) (u : Grid a A), Window p B n a f w ∧ Hit t c j u f w

omit [Fintype L] in
theorem hit_of_fixed (j : Word n I) (u : Grid a A) (F : Extended n a A → K)
    (h : ∀ l x, Fixed (f l) (w l) (fun v => F (Function.update x l v)))
    (he : evaluate t c j u F ≠ 0) : Hit t c j u f w :=
  ⟨F,fun l x => (h l x).relations,he⟩

theorem SparseHit.alternating (h : SparseHit t c p) : SparseAlternating t c p := by
  intro B
  obtain ⟨n,hn,a,f,w,j,u,⟨hf,hw⟩,F,hF,he⟩ := h B
  have h0 : evaluate t c j u 0 = 0 := by simp [evaluate]
  have hl (R H : Extended n a A → K) (b : K) :
      evaluate t c j u (fun x => R x - b * H x) =
        evaluate t c j u R - b * evaluate t c j u H := by
    unfold evaluate
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  obtain ⟨x,hx,hx'⟩ := hF.extract hf _ h0 hl he
  refine ⟨n,hn,j,fun l => group (regular (n := n) (a := a l) (x l)),
    fun l => fix K (x l) (u l),hx',fun l => fixed_free _ _ _,?_⟩
  intro l y hy
  obtain ⟨t,ht,ht'⟩ := hw l
  exact ⟨_,ht,fixed_diagram (hx l).content ht' hy⟩

/-- A single joint array of coefficients, no factorization, dimension
estimate, column permutations, or evaluation periods in the premise. -/
def RationalHit (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → SparseHit t c p

theorem RationalHit.free (h : RationalHit K L) : RationalFree K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).alternating

theorem RationalHit.sparse (h : RationalHit K L) : RationalSparse K L := h.free.sparse

theorem RationalHit.detection (h : RationalHit K L) : RationalDetection K L := h.free.detection

#print axioms hit_of_fixed
#print axioms SparseHit.alternating
#print axioms RationalHit.sparse
#print axioms RationalHit.detection
end
end SmithMixed.Flag.Joint.Highest
