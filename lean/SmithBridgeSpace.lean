import SmithBridgeMass

/-! Independent triangular families on a rectangle, with possibly
different pivot orders on its two sides. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A : Type} [Field K] [Fintype A]

def Tri (P : A → Prop) (F : A → A → K) :=
  ∃ m : A → ℕ, Function.Injective m ∧
    ∀ i, P i → F i i ≠ 0 ∧ ∀ j, F i j ≠ 0 → m i ≤ m j

theorem Tri.rank {P : A → Prop} {F : A → A → K} (h : Tri P F)
    (R : A → Prop) [DecidablePred R] [DecidablePred P] :
    Fintype.card {i // R i ∧ P i} ≤
      (Matrix.of fun (i : {i // R i ∧ P i}) (j : {j // R j}) => F i j).rank := by
  classical
  obtain ⟨m,hi,ht⟩ := h
  let X := {i // R i ∧ P i}
  let M := Matrix.of fun (i : X) (j : {j // R j}) => F i j
  let e := fun i : X => (⟨i.val,i.property.1⟩ : {j // R j})
  have hd : (M.submatrix id e).det ≠ 0 := by
    rw [tri_det (M := M.submatrix id e) (f := fun i : X => m i) (hi.comp Subtype.val_injective)
      (fun i j he => (ht _ i.property.2).2 j he)]
    exact prod_ne_zero_iff.mpr fun i _ => (ht _ i.property.2).1
  exact (rank_of_det_ne_zero hd).symm.le.trans (rank_submatrix_le M id e)

theorem rectangle {P Q : A → Prop} {F G : A → A → K} (R : A → Prop)
    [DecidablePred R] (hf : Tri P F) (hg : Tri Q G)
    (hh : ∀ i j, R i → P i → R j → Q j → ∑ k : {k // R k}, F i k * G j k = 0) :
    (∑ i, if R i then ind P i + ind Q i - 1 else 0) ≤ 0 := by
  classical
  let M := Matrix.of fun (i : {i // R i ∧ P i}) (j : {j // R j}) => F i j
  let N := Matrix.of fun (i : {i // R i ∧ Q i}) (j : {j // R j}) => G i j
  have he : M * Nᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    exact hh i j i.property.1 i.property.2 j.property.1 j.property.2
  have h := rank_add_rank_le_card_of_mul_eq_zero he
  rw [rank_transpose] at h
  have ht := (Nat.add_le_add (hf.rank R) (hg.rank R)).trans h
  have hc : (Fintype.card {i // R i ∧ P i} : ℝ) + Fintype.card {i // R i ∧ Q i} ≤
      Fintype.card {i // R i} := by exact_mod_cast ht
  simp only [Fintype.card_subtype,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero] at hc
  rw [← sum_add_distrib] at hc
  have hs := sub_nonpos.mpr hc
  rw [← sum_sub_distrib] at hs
  refine le_trans (sum_le_sum fun i _ => ?_) hs
  by_cases h : R i <;> simp [h,ind]

theorem grid_bound {B : Type} [Fintype B] (p : Law A) (q : Law B)
    {P : A × B → Prop} {Q : B × A → Prop}
    {F : A × B → A × B → K} {G : B × A → B × A → K}
    (hf : Tri P F) (hg : Tri Q G)
    (hp : ∀ i, P i → ∀ k, F i k ≠ 0 → p.w i.1 ≤ p.w k.1)
    (hq : ∀ j, Q j → ∀ k, G j k ≠ 0 → q.w j.1 ≤ q.w k.1)
    (ho : ∀ i j, P i → Q j → ∑ k, F i k * G j k.swap = 0) :
    mass (p.prod q) P + mass (q.prod p) Q ≤ 1 := by
  classical
  have hs : Tri (fun i : A × B => Q i.swap) (fun i k => G i.swap k.swap) := by
    obtain ⟨m,hi,hh⟩ := hg
    exact ⟨fun i => m i.swap,hi.comp (Equiv.prodComm _ _).injective,
      fun i h => ⟨(hh _ h).1,fun k => (hh _ h).2 k.swap⟩⟩
  have hb : (p.prod q).mean (fun i => ind P i + ind Q i.swap - 1) ≤ 0 := by
    apply box_bound
    intro a b
    let R := fun i : A × B => a ≤ p.w i.1 ∧ b ≤ q.w i.2
    refine rectangle R hf hs (fun i j hi hP hj hQ => ?_)
    rw [← sum_subtype (univ.filter R) (p := R) (by simp) (fun k => F i k * G j.swap k.swap)]
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) (ho i j.swap hP hQ)
    intro k _ hne
    by_contra hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
    exact hne (mem_filter.mpr ⟨mem_univ _,hi.1.trans (hp _ hP _ h1),hj.2.trans (hq _ hQ _ h2)⟩)
  unfold mass
  rw [← prod_swap p q]
  simpa only [Law.mean,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,
    Law.total,sub_nonpos] using hb

#print axioms grid_bound
end
end SmithMixed.Flag.Bridge
