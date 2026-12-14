import SmithWitnessShear

/-! No separated product is assumed. The input may be a joint
coefficient array on all legs whose slices satisfy the linear equations. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L : Type} [Field K] [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {n : L → ℕ} {f w : ∀ l, A l → ℕ}

abbrev Grid (n : L → ℕ) (A : L → Type) := ∀ l, Word (n l) (A l)

def JointRelations (f w : ∀ l, A l → ℕ) (F : Grid n A → K) :=
  ∀ (l : L) (x : Grid n A), Relations (f l) (w l) (fun u => F (Function.update x l u))

def standardProduct (K : Type) [Field K] (x y : Grid n A) :=
  ∏ l, alternant K (group (col (x l))) (x l) (y l)

variable {F : Grid n A → K}
    {r : ∀ l, Word (n l) (A l) → ℕ}

omit [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] [DecidableEq L] in
theorem prod_unit (x : Grid n A) [∀ l, DecidableEq (A l)] :
    standardProduct K x x = 1 := prod_eq_one fun _ _ => unit _ _

omit [∀ l, Fintype (A l)] in
theorem prod_apply (x y : Grid n A) (l : L) (u : Word (n l) (A l)) :
    standardProduct K x (Function.update y l u) =
      (∏ i ∈ univ.erase l, alternant K (group (col (x i))) (x i) (y i)) *
        alternant K (group (col (x l))) (x l) u := by
  unfold standardProduct
  rw [← prod_erase_mul _ _ (mem_univ l),Function.update_self]
  refine congrArg (· * _) (prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem prod_relations (x : Grid n A) (h : ∀ l, Standard (f l) (w l) (x l)) :
    JointRelations f w (standardProduct K x) := by
  classical
  intro l y
  have hh := (h l).relations K
  constructor
  · intro u hu
    rw [prod_apply] at hu
    exact hh.content _ (mul_ne_zero_iff.mp hu).2
  intro i j hij z S hs
  have he := hh.vanish i j hij z S hs
  let c := ∏ k ∈ univ.erase l, alternant K (group (col (x k))) (x k) (y k)
  simp only [test,prod_apply]
  have hz := congrArg (c * ·) he
  simp only [test,mul_sum,mul_ite,mul_zero,c] at hz
  exact hz

omit [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] in
def sumRank (r : ∀ l, Word (n l) (A l) → ℕ) (x : Grid n A) := ∑ l, r l (x l)

omit [∀ l, DecidableEq (A l)] [∀ l, Fintype (A l)] in
theorem slice_first {x : Grid n A}
    (ho : ∀ l u v, key (f l) u < key (f l) v → r l u < r l v)
    (hx : F x ≠ 0) (hm : ∀ y, F y ≠ 0 → sumRank r x ≤ sumRank r y)
    (l : L) : First (f l) (fun u => F (Function.update x l u)) (x l) := by
  refine ⟨by simpa using hx,fun u hu => le_of_not_gt fun hlt => ?_⟩
  apply (hm _ hu).not_gt
  refine sum_lt_sum (fun i _ => ?_) ⟨l,mem_univ _,?_⟩
  · by_cases hi : i = l
    · subst i; rw [Function.update_self]; exact (ho _ _ _ hlt).le
    rw [Function.update_of_ne hi]
  rw [Function.update_self]
  exact ho _ _ _ hlt

omit [DecidableEq L] [∀ l, Fintype (A l)] in
theorem prod_strict {x y : Grid n A} (hf : ∀ l, Function.Injective (f l))
    (ho : ∀ l u v, key (f l) u < key (f l) v → r l u < r l v)
    (hs : ∀ l, Standard (f l) (w l) (x l)) (hh : standardProduct K x y ≠ 0)
    (hn : y ≠ x) : sumRank r x < sumRank r y := by
  have hl (l : L) : key (f l) (x l) ≤ key (f l) (y l) := by
    obtain ⟨a,ha,he⟩ := supported (prod_ne_zero_iff.mp hh l (mem_univ _))
    exact ((hs l).minimal ha).trans_eq (congrArg (key (f l)) he)
  obtain ⟨l,hle⟩ := Function.ne_iff.mp hn
  refine sum_lt_sum (fun i _ => ?_) ⟨l,mem_univ _,ho l _ _
    ((hl l).lt_of_ne (fun he => hle (key_injective (hf l) he.symm)))⟩
  rcases (hl i).eq_or_lt with he | hlt
  · exact (congrArg (r i) (key_injective (hf i) he)).le
  exact (ho i _ _ hlt).le

theorem JointRelations.extract (hf : ∀ l, Function.Injective (f l))
    (h : JointRelations f w F)
    (E : (Grid n A → K) → K) (h0 : E 0 = 0)
    (hl : ∀ F H c, E (fun x => F x - c * H x) = E F - c * E H) (he : E F ≠ 0) :
    ∃ x : Grid n A, (∀ l, Standard (f l) (w l) (x l)) ∧ E (standardProduct K x) ≠ 0 := by
  classical
  choose r hi ho using fun l => refine_order (key (n := n l) (f l))
  obtain ⟨ord,hord,hsm⟩ := refine_order (sumRank r)
  let S := univ.filter (fun x => ∃ H, JointRelations f w H ∧ E H ≠ 0 ∧ H x ≠ 0 ∧
    ∀ y, H y ≠ 0 → ord x ≤ ord y)
  have select (H : Grid n A → K) (hh : E H ≠ 0) :
      ∃ x, H x ≠ 0 ∧ ∀ y, H y ≠ 0 → ord x ≤ ord y := by
    have hn : H ≠ 0 := fun h' => hh (by rw [h',h0])
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
    obtain ⟨x,hx,hmin⟩ := exists_min_image (univ.filter (fun x => H x ≠ 0)) (ord)
      ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    exact ⟨x,(mem_filter.mp hx).2,fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  obtain ⟨x₀,hx₀⟩ := select F he
  have hn : S.Nonempty := ⟨x₀,mem_filter.mpr ⟨mem_univ _,F,h,he,hx₀⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (ord) hn
  obtain ⟨H,hH,heH,h1,hmin⟩ := (mem_filter.mp hx).2
  have hm (y : Grid n A) (hy : H y ≠ 0) : sumRank r x ≤ sumRank r y :=
    le_of_not_gt fun hlt => (hsm _ _ hlt).not_ge (hmin _ hy)
  have hs (l : L) := (hH l x).standard (hf l) (slice_first ho h1 hm l)
  refine ⟨x,hs,?_⟩
  intro hz
  let R := fun y => H y - H x * standardProduct K x y
  have hr : JointRelations f w R := fun l y =>
    (hH l y).subtract (prod_relations x hs l y) _
  have er : E R ≠ 0 := by
    dsimp [R]
    rw [hl,hz,mul_zero,sub_zero]
    exact heH
  obtain ⟨y,hy⟩ := select R er
  have hle := hmax y (mem_filter.mpr ⟨mem_univ _,R,hr,er,hy⟩)
  have hne : y ≠ x := fun he => hy.1 (by rw [he]; simp [R,prod_unit])
  by_cases hh : H y = 0
  · have hau : standardProduct K x y ≠ 0 := fun hu => hy.1 (by simp [R,hu,hh])
    exact (hsm _ _ (prod_strict hf ho hs hau hne)).not_ge hle
  exact hne (hord (le_antisymm hle (hmin _ hh)))

#print axioms prod_relations
#print axioms JointRelations.extract
end
end SmithMixed.Flag.Joint.Highest
