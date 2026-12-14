import SmithLiftColumns

/-! A passive functional at each charged entry may have arbitrary
lower-weight terms for one common additive weight. The column actions
preserve total weight, so none of those terms causes cancellation. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L E I : Type} [Field K] [Fintype E] [Fintype I] [Fintype L]
    {A : L → Type} {t : Chart E A} {c : I → E → K}
    {g : ∀ l, A l → ℝ} {n : ℕ}

def weight (t : Chart E A) (g : ∀ l, A l → ℝ) (e : E) := ∑ l, g l (t.ix l e)

def lin (c : I → E → K) (w : I → K) (e : E) := ∑ i, w i * c i e

def Leading (t : Chart E A) (c : I → E → K) (g : ∀ l, A l → ℝ) (x : E) :=
  ∃ w, lin c w x ≠ 0 ∧ ∀ y, lin c w y ≠ 0 → y ≠ x → weight t g y < weight t g x

def rowWord (t : Chart E A) (x : Word n E) : Regular n A :=
  fun l => (tensorChart n t).ix l x

def coeffWord (w : Fin n → I → K) (j : Word n I) := ∏ k, w k (j k)

def probe (w : Fin n → I → K) (H : Regular n A → K) : ArrayForm I n A K :=
  fun j y => coeffWord w j * H y

omit [Fintype L] in
theorem contract_probe (t : Chart E A) (c : I → E → K)
    (w : Fin n → I → K) (H : Regular n A → K) :
    contract t c (probe w H) =
      ∑ y : Word n E, (∏ k, lin c (w k) (y k)) * H (rowWord t y) := by
  unfold contract insertData
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [probe,lin,Fintype.prod_sum,sum_mul,prod_mul_distrib,tensorCoeff,coeffWord,
    smul_eq_mul]
  unfold rowWord
  refine sum_congr rfl fun j _ => ?_
  ring

variable [∀ l, DecidableEq (A l)]

omit [Fintype E] in
theorem weight_eq {x y : Word n E}
    (h : standardProduct K (rowWord t x) (rowWord t y) ≠ 0) :
    ∑ k, weight t g (y k) = ∑ k, weight t g (x k) := by
  unfold weight
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun l _ => ?_
  obtain ⟨σ,_,he⟩ := supported (prod_ne_zero_iff.mp h l (mem_univ _))
  change (∑ k, g l (rowWord t y l k)) = _
  rw [← he]
  exact Equiv.sum_comp σ (fun k => g l (rowWord t x l k))

theorem detect_word (x : Word n E) (hx : ∀ k, Leading t c g (x k)) :
    ∃ w, contract t c (probe w (standardProduct K (rowWord t x))) ≠ 0 := by
  classical
  choose w hw hi using hx
  refine ⟨w,?_⟩
  rw [contract_probe,sum_eq_single x]
  · rw [prod_unit,mul_one]
    exact prod_ne_zero_iff.mpr fun k _ => hw k
  · intro y _ hne
    by_contra hv
    have hh := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1
    have he := weight_eq (g := g) (mul_ne_zero_iff.mp hv).2
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
    apply he.not_lt
    refine sum_lt_sum (fun k hk => ?_) ⟨i,mem_univ _,hi i _ (hh i (mem_univ _)) hi'⟩
    by_cases h : y k = x k
    · exact (congrArg (weight t g) h).le
    exact (hi k _ (hh k hk) h).le
  · simp

omit [Fintype I] [Fintype L] in
theorem probe_relations [DecidableEq L] [∀ l, Fintype (A l)]
    {f b : ∀ l, A l → ℕ} {H : Regular n A → K}
    (hh : JointRelations f b H) (w : Fin n → I → K) (j : Word n I) :
    JointRelations f b (probe w H j) := by
  intro l x
  constructor
  · exact fun y hy => (hh l x).content y (mul_ne_zero_iff.mp hy).2
  intro i k hik z S hs
  have he := congrArg (coeffWord w j * ·) ((hh l x).vanish i k hik z S hs)
  simpa only [test,probe,mul_sum,mul_ite,mul_zero] using he

#print axioms detect_word
#print axioms probe_relations
end
end SmithMixed.Flag.Joint.Highest
