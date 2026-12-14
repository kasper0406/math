import SmithRootAncilla

/-! A pair of copies can be peeled in the presence of an arbitrary
third grouped tensor. This yields an exact identity for every power. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] [CharP K 2] (v : Valuation K ℝ≥0)
    (s : v.valuationSubring) (hv : DenseLengths v)
    (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

omit [CharP K 2] in
theorem leaf_bound {A : Type} [DecidableEq A] (U : Matrix A A K)
    (h : ∀ i j, v (U i j) ≤ 1) (x : V) (i j : A) : v (leaves U x i j) ≤ 1 := by
  cases x
  · by_cases he : i = j <;> simp [leaves,Matrix.one_apply,he]
  exact h i j

include hv hu hl in
theorem absorption {Q : V → Type} [∀ x,Fintype (Q x)] (H : (∀ x,Q x) → K) :
    treePrice v own (physicalProduct (funVal (s:K)) (physicalProduct (funVal (s:K)) H)) u l =
      treePrice v own (funVal (0:K)) u l +
        treePrice v own (physicalProduct (funVal (s:K)) H) u l := by
  let T := leaves (shear (s:K))
  have hi (x) : T x * T x = 1 := by cases x <;> simp [T,leaves,shear_self]
  have hb : ∀ x i j, v (T x i j) ≤ 1 := leaf_bound v _ (shear_bounded v _ s.property)
  rw [← tree.assoc_price v own (funVal (s:K)) H (funVal (s:K)) u l hu hl,
    ← tree.ancilla_iso v own T _ H T hi hb hb u l hu hl]
  unfold T
  rw [shear_val,tree.assoc_price v own _ _ _ u l hu hl,tree.swap_price v own _ _ u l hu hl,
    tree.assoc_price v own _ _ _ u l hu hl,W_add v _ u l hu hl hv,
    tree.swap_price v own H _ u l hu hl]

def copies (F : (V → D) → K) (n : ℕ) (x : V → Fin n → D) :=
  ∏ i : Fin n, F (fun a => x a i)

variable (F : (V → D) → K)

omit [CharP K 2] in
include hu hl in
theorem one_copy :
    treePrice v own (copies F 1) u l = treePrice v own F u l := by
  let e : (Fin 1 → D) ≃ D := ⟨fun y => y 0,fun j _ => j,
    fun y => funext fun i => by fin_cases i; rfl,fun _ => rfl⟩
  refine Eq.trans ?_ (tree.relabel v own F (fun _ => e) u l hu hl)
  exact congrArg (fun G => treePrice v own G u l) (funext fun x => by
    simp [copies,e])

omit [CharP K 2] in
include hu hl in
theorem next_copy (n : ℕ) :
    treePrice v own (copies F (n+1)) u l =
      treePrice v own (physicalProduct F (copies F n)) u l := by
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => D)).symm
  refine Eq.trans ?_ (tree.relabel v own (physicalProduct F (copies F n)) (fun _ => e) u l hu hl)
  exact congrArg (fun G => treePrice v own G u l) (funext fun x => by
    unfold copies
    rw [Fin.prod_univ_succ]
    rfl)

omit [CharP K 2] in
include hu hl in
theorem two_copies (n : ℕ) :
    treePrice v own (copies F (n+2)) u l =
      treePrice v own (physicalProduct F (physicalProduct F (copies F n))) u l := by
  let e := (Fin.consEquiv (fun _ : Fin (n+2) => D)).symm.trans
    (Equiv.prodCongr (Equiv.refl D) (Fin.consEquiv (fun _ : Fin (n+1) => D)).symm)
  refine Eq.trans ?_ (tree.relabel v own (physicalProduct F (physicalProduct F (copies F n)))
    (fun _ => e) u l hu hl)
  exact congrArg (fun G => treePrice v own G u l) (funext fun x => by
    unfold copies
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    rfl)

include hv hu hl in
theorem all_powers (n : ℕ) :
    treePrice v own (copies (funVal (s:K)) (n+1)) u l =
      n • treePrice v own (funVal (0:K)) u l + treePrice v own (funVal (s:K)) u l := by
  induction n with
  | zero => rw [zero_smul,zero_add,one_copy v u l hu hl,zero_add]
  | succ n ih =>
    rw [two_copies v u l hu hl,absorption v s hv u l hu hl,
      ← next_copy v u l hu hl,ih,add_comm (treePrice v own (funVal (0:K)) u l),succ_nsmul]
    ac_rfl

#print axioms absorption
#print axioms all_powers
end
end SmithGauge.InseparableStar.Root
