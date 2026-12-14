import SmithOverlapPivot

/-! The sum of row scores bounds the integrated cost of the pivot
filtration for each diagonal block. Different coordinates use different
elimination thresholds, while their triangular order is held fixed. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K B T : Type} [Field K] [Fintype B] [DecidableEq B] [Fintype T]

theorem priced_eliminate (q : Law B) (g : B → ℕ) (hi : Function.Injective g)
    (ho : ∀ i j, q.w i < q.w j → g i < g j)
    (V : T → B → K) (u : T → ℝ) (z : B → ℝ)
    (hz : ∀ b, ¬ Pivot g (mask V (fun t => u t < z b)) b) :
    ∃ N : Matrix B B K, Adapted q N ∧ ∀ b t, ∑ j, N b j * V t j ≠ 0 → z b ≤ u t := by
  classical
  choose c hc he using fun b => dependent (hz b)
  let N := Matrix.of fun i j => (if i = j then 1 else 0) - c i j
  have ht (i j) (h : N i j ≠ 0) : g i ≤ g j := by
    by_cases hh : i = j
    · rw [hh]
    exact (hc i j (fun hn => h (by simp [N,hh,hn]))).le
  refine ⟨N,⟨?_,fun i j h => le_of_not_gt fun hlt => (ho _ _ hlt).not_ge (ht _ _ h)⟩,?_⟩
  · rw [tri_det hi ht]
    exact prod_ne_zero_iff.mpr fun i _ => by
      have hh : c i i = 0 := by_contra fun hn => lt_irrefl _ (hc _ _ hn)
      simp [N,hh]
  intro b t hn
  by_contra! hh
  have he' : ∑ j, c b j * V t j = V t b := by simpa [mask,hh] using he b t
  apply hn
  simp [N,sub_mul,sum_sub_distrib,he']

variable {A I : Type} [Fintype I] [Fintype A] [DecidableEq A] {X : I → A → B → K}
    {p : Law A} {q : Law B} {d : I → ℝ} {e : ℝ} {M : Matrix A A K}

def rows (X : I → A → B → K) (M : Matrix A A K) (t : I × A) (b : B) :=
  ∑ a, M t.2 a * X t.1 a b

theorem layer_cost (h : Offset X p q d e) (hq : ∀ b, 0 < q.w b)
    (hm : Adapted p M) (g : B → ℕ) (hi : Function.Injective g)
    (ho : ∀ i j, q.w i < q.w j → g i < g j) (u : A → ℝ) :
    (∀ b, Pivot g (rows X M) b) ∧ ∃ z : B → ℝ, e + q.mean z ≤ p.mean u ∧
      ∀ a b, z b < a ↔ Pivot g (mask (rows X M) (fun t => u t.2 - d t.1 < a)) b := by
  obtain ⟨N,hn,he⟩ := eliminate q g hi ho (rows X M)
  have hh (b) : Pivot g (rows X M) b := by
    obtain ⟨i,a,ha⟩ := visible h hq hm hn b
    exact he b (i,a) ha
  obtain ⟨z,_,hz⟩ := earliest (rows X M) g (fun t => u t.2 - d t.1) hh
  obtain ⟨V,hv,hv'⟩ := priced_eliminate q g hi ho (rows X M) (fun t => u t.2 - d t.1) z
    (fun b => (hz (z b) b).not.mp (lt_irrefl _))
  refine ⟨hh,z,?_,hz⟩
  have hu : e ≤ p.mean u + q.mean (fun b => -z b) := by
    refine h _ _ hm hv _ _ (fun i a b ha => ?_)
    have hk : z b ≤ u a - d i := hv' b (i,a) ha
    linarith
  have heq : q.mean (fun b => -z b) = -q.mean z := by simp [Law.mean]
  rw [heq] at hu
  linarith

#print axioms layer_cost
end
end SmithMixed.Flag.Bridge.Overlap
