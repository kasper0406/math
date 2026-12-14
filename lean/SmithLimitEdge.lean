import SmithLimitModel

/-! Each nonempty prefix may lose C in its minor. Subtracting C from
each endpoint score covers this loss for every prefix simultaneously. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n k : ℕ}

variable (M : Sq L n) (N : Sq (Ext v) n) (a b : Fin n → ℝ)
    (p q : Equiv.Perm (Fin n)) {C : ℝ} (hC : 0 ≤ C) (hM : Minors v C M N)
    (hm : ∀ k (h : k ≤ n), (N.submatrix (fun j : Fin k => p (j.castLE h))
      (fun j : Fin k => q (j.castLE h))).det ≠ 0)

include hC hM hm in
theorem first_sum (hk : k ≤ n) :
    (∑ i ∈ range k, listed (fun j => a (p j)+b (q j)-2*C) i) ≤
      path v M a b k 1 := by
  by_cases hz : k = 0
  · simp [hz,path]
  let f := (Fin.castLEEmb hk).trans p.toEmbedding
  let g := (Fin.castLEEmb hk).trans q.toEmbedding
  obtain ⟨he,hg⟩ := hM ⟨k,Nat.lt_succ_iff.mpr hk⟩ _ _ (minor_ne N f g (hm k hk))
  let c := fun (i j : Set.powersetCard (Fin n) k) =>
    (∑ u ∈ i.val, a u) + (∑ u ∈ j.val, b u)
  have bd : BddAbove {z | ∃ i j, 0 < v (compound k M i j) ∧
      Real.log (v (compound k M i j)) + 1*c i j = z} := by
    refine Set.Finite.bddAbove ((Set.finite_range
      (fun z : Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k =>
        Real.log (v (compound k M z.1 z.2)) + 1*c z.1 z.2)).subset ?_)
    rintro z ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  rw [path,ite_eq_right hz]
  refine le_trans ?_ (le_csSup bd ⟨subset f,subset g,he,rfl⟩)
  have hh (i : Fin k) : i.val < n := i.isLt.trans_le hk
  have heq : (∑ i ∈ range k, listed (fun j => a (p j)+b (q j)-2*C) i) =
      c (subset f) (subset g) - k*(2*C) := by
    simp only [c,subset,sum_map]
    rw [Finset.sum_range,← sum_add_distrib,show (k:ℝ)*(2*C) = ∑ _ : Fin k, 2*C by simp,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [listed,dite_eq_left (hh i)]
    rfl
  rw [heq,one_mul]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  linarith only [hg,hC,mul_le_mul_of_nonneg_right hk1 hC]

include hC hM hm in
theorem pay (hn : 0 < n)
    (ho : Antitone (fun j => a (p j)+b (q j)))
    {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    partitionFee w (fun i => l*(a (p i)-C)) (fun i => l*(b (q i)-C)) ≤
      l * edge n (l/w) (path v M a b) 1 := by
  let D := path v M a b
  let F := listed (fun j => a (p j)+b (q j)-2*C)
  let Y := fun i => l*inc D i 1
  have he : partitionFee w (fun i => l*(a (p i)-C)) (fun i => l*(b (q i)-C)) =
      fee n w (fun i => l*F i) := by
    rw [partitionFee,fee,sum_range,one_div,div_inv_eq_mul,mul_comm w]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [show F i.val = a (p i)+b (q i)-2*C by simp [F,listed]]
    congr 1
    ring
  rw [he,← fee_edge _ _ hw hl]
  have hi (i) (h : i+1 < n) : l*F (i+1) ≤ l*F i := by
    have hu : i < n := by omega
    unfold F listed
    rw [dite_eq_left h,dite_eq_left hu]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (ho (show (⟨i,hu⟩ : Fin n) ≤ ⟨i+1,h⟩ from Nat.le_succ i)) le_rfl) hl.le
  have hx (j) (hj : j ≤ n) :
      ∑ i ∈ range j, l*F i ≤ 1*(∑ i ∈ range j, Y i)+0*(∑ i ∈ range j,Y i) := by
    rw [one_mul,zero_mul,add_zero]
    unfold Y
    rw [← mul_sum,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [show (∑ i ∈ range j, inc D i 1) = D j 1-D 0 1 from sum_range_sub (fun k => D k 1) j,
      show D 0 1 = 0 from by simp [D,path],sub_zero]
    exact first_sum v M N a b p q hC hM hm hj
  simpa only [one_mul,zero_mul,add_zero] using
    fee_compare hn hw zero_le_one le_rfl (add_zero 1) (fun i => l*F i) Y Y hi hx

#print axioms pay

end
end SmithGauge.Limit
