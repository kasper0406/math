import SmithReductionOrder

/-! A sequence of unit minors in the residue pairing pays for the
entire matched support partition at every positive parameter. -/
namespace SmithGauge.Reduction
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n k : ℕ}

open IsLocalRing
variable (M : Matrix (Fin n) (Fin n) v.valuationSubring) (a b : Fin n → ℝ)
    (p q : Equiv.Perm (Fin n))

def pivots : Prop :=
  ∀ k (h : k ≤ n), ((M.map (residue _)).submatrix (fun j : Fin k => p (j.castLE h))
    (fun j : Fin k => q (j.castLE h))).det ≠ 0

def listed (a : Fin n → ℝ) (i : ℕ) := if h : i < n then a ⟨i,h⟩ else 0

theorem initial_sum (hm : pivots v M p q) (hk : k ≤ n) :
    (∑ i ∈ range k, listed (fun j => a (p j)+b (q j)) i) ≤
      path v (M.map v.valuationSubring.subtype) a b k 1 := by
  by_cases hz : k = 0
  · simp [hz,path]
  let f := (Fin.castLEEmb hk).trans p.toEmbedding
  let g := (Fin.castLEEmb hk).trans q.toEmbedding
  let A := M.map v.valuationSubring.subtype
  have he := minor_unit v M f g (hm k hk)
  let c := fun (i j : Set.powersetCard (Fin n) k) =>
    (∑ u ∈ i.val, a u) + (∑ u ∈ j.val, b u)
  have bd : BddAbove {z | ∃ i j, 0 < v (compound k A i j) ∧
      Real.log (v (compound k A i j)) + 1*c i j = z} := by
    refine Set.Finite.bddAbove ((Set.finite_range
      (fun z : Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k =>
        Real.log (v (compound k A z.1 z.2)) + 1*c z.1 z.2)).subset ?_)
    rintro z ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  rw [path,ite_eq_right hz]
  apply le_csSup bd
  refine ⟨subset f,subset g,?_,?_⟩
  · rw [show A = _ from rfl,he]; exact zero_lt_one
  · have hh (i : Fin k) : i.val < n := i.isLt.trans_le hk
    rw [show A = _ from rfl,he,NNReal.coe_one,Real.log_one,one_mul,zero_add]
    simp only [c,subset,sum_map]
    rw [Finset.sum_range,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [listed,dite_eq_left (hh i)]
    rfl

theorem partition (hm : pivots v M p q) (hn : 0 < n)
    (ho : Antitone (fun j => a (p j)+b (q j)))
    {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    partitionFee w (fun i => l*a (p i)) (fun i => l*b (q i)) ≤
      l * edge n (l/w) (path v (M.map v.valuationSubring.subtype) a b) 1 := by
  let D := path v (M.map v.valuationSubring.subtype) a b
  let F := listed (fun j => a (p j)+b (q j))
  let Y := fun i => l*inc D i 1
  have he : partitionFee w (fun i => l*a (p i)) (fun i => l*b (q i)) =
      fee n w (fun i => l*F i) := by
    rw [partitionFee,fee,sum_range,one_div,div_inv_eq_mul,mul_comm w]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [show F i.val = a (p i)+b (q i) by simp [F,listed]]
    congr 1
    ring
  rw [he,← fee_edge _ _ hw hl]
  have hi (i) (h : i+1 < n) : l*F (i+1) ≤ l*F i := by
    have hu : i < n := by omega
    unfold F listed
    rw [dite_eq_left h,dite_eq_left hu]
    exact mul_le_mul_of_nonneg_left (ho (show (⟨i,hu⟩ : Fin n) ≤ ⟨i+1,h⟩ from Nat.le_succ i)) hl.le
  have hx (j) (hj : j ≤ n) :
      ∑ i ∈ range j, l*F i ≤ 1*(∑ i ∈ range j, Y i)+0*(∑ i ∈ range j,Y i) := by
    rw [one_mul,zero_mul,add_zero]
    unfold Y
    rw [← mul_sum,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [show (∑ i ∈ range j, inc D i 1) = D j 1-D 0 1 from sum_range_sub (fun k => D k 1) j,
      show D 0 1 = 0 from by simp [D,path],sub_zero]
    exact initial_sum v M a b p q hm hj
  simpa only [one_mul,zero_mul,add_zero] using
    fee_compare hn hw zero_le_one le_rfl (add_zero 1) (fun i => l*F i) Y Y hi hx

#print axioms partition

end
end SmithGauge.Reduction
