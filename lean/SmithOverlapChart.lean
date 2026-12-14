import SmithOverlapApart

/-! Exact coefficients of the product after reducing spectator
positions. Zero tests are performed after summing repeated entries. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {l r : L} {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : I → Chart E A} {s : J → Chart F B} {c : I → E → K} {d : J → F → K}

theorem rest_comm (l r : L) : rest r l = rest l r := by
  ext i
  simp only [rest,mem_erase]
  tauto

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] in
theorem cross_split (h : l ≠ r) (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (M : ∀ i, Matrix (A i × B i) (A i × B i) K) (x : ∀ i, A i × B i)
    (U : ∀ i, Matrix (A i) (A i) K) (a : ∀ i, A i)
    (V : ∀ i, Matrix (B i) (B i) K) (b : ∀ i, B i)
    (hm : ∀ e f i, i ∈ rest l r →
      M i (x i) ((t.prod s).ix i (e,f)) = U i (a i) (t.ix i e) * V i (b i) (s.ix i f)) :
    cross (flat l r t (residue r l t c U a)) (flat r l s (residue l r s d V b))
        ((M l).submatrix Prod.swap Prod.swap) (M r) (x l).swap (x r) =
      act (t.prod s) (fun u => c u.1 * d u.2) M x := by
  classical
  unfold Bridge.cross part
  simp only [flat_first,sum_mul_sum]
  rw [sum_comm]
  rw [act,Fintype.sum_prod_type (α₁ := E)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_rest h,prod_congr rfl (hm e f),prod_mul_distrib,Fintype.sum_prod_type,sum_comm]
  simp only [residue,rest_comm l r,Chart.prod,Matrix.submatrix_apply,Prod.swap_swap,
    Prod.swap_prod_mk,ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

theorem mixed_entry (h : l ≠ r) (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (M : ∀ i, Matrix (A i × B i) (A i × B i) K)
    (U : ∀ i, Matrix (A i) (A i) K) (V : ∀ i, Matrix (B i) (B i) K)
    (z : ∀ i, A i × B i → ℝ) (u : ∀ i, A i → ℝ) (v : ∀ i, B i → ℝ)
    (ha : ∀ i ∈ rest l r, Apart (p i) (q i) (M i) (z i) (U i) (V i) (u i) (v i))
    (d₀ : ℝ) (hb : ∀ x, act (t.prod s) (fun e => c e.1 * d e.2) M x ≠ 0 → d₀ ≤ ∑ i, z i (x i))
    (a : ∀ i, A i) (b : ∀ i, B i) (i : B l × A l) (j : A r × B r)
    (he : cross (flat l r t (residue r l t c U a)) (flat r l s (residue l r s d V b))
      ((M l).submatrix Prod.swap Prod.swap) (M r) i j ≠ 0) :
    (0 - ∑ k ∈ rest r l, u k (a k)) + (d₀ - ∑ k ∈ rest l r, v k (b k)) ≤
      z l i.swap + z r j := by
  obtain ⟨x,hl,hr,hx⟩ := replaceTwo (V := fun i => A i × B i) h
    (fun k => (a k,b k)) i.swap j
  have hh := cross_split h t s c d M x U a V b (by
    intro e f k hk
    rw [hx k hk]
    exact (ha k hk).entries _ _ _ _)
  rw [hl,hr,Prod.swap_swap] at hh
  have ht := hb x (hh.symm.trans_ne he)
  have he' : (∑ k ∈ rest l r, z k (x k)) = ∑ k ∈ rest l r, (u k (a k) + v k (b k)) :=
    sum_congr rfl fun k hk => by rw [hx k hk, (ha k hk).scores]
  rw [sum_rest h,hl,hr,he',sum_add_distrib] at ht
  rw [rest_comm l r]
  linarith

#print axioms mixed_entry
end
end SmithMixed.Flag.Bridge.Overlap
