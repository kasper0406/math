import SparseWorstRelax

/-! Quadratic relaxation budget for any finite multiset of schedules.
The test is chosen after the multiset and before the schedule draw. -/
namespace SparseWords
noncomputable section
open Finset SparseGraph
open scoped Classical

theorem growth (l : ℕ) : (l+1)*(l+1) ≤ 4^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [pow_succ]
    nlinarith only [ih,Nat.zero_le l]

theorem estimates {K n : ℕ} (hk : 0 < K) (hn : (8*K)*K ≤ n) :
    8*n ≤ 4^(n/K) ∧ n*n/(K*K) ≤ 4*(n/K)*(n/K) := by
  let l := n / K
  have large : 8*K ≤ l := (Nat.le_div_iff_mul_le hk).mpr hn
  have lt : n < K*(l+1) := Nat.lt_mul_div_succ n hk
  constructor
  · refine le_trans ?_ (growth l)
    nlinarith only [lt, Nat.mul_le_mul_right (l+1) large, Nat.zero_le l]
  · have h : n ≤ K*(2*l) := lt.le.trans (Nat.mul_le_mul_left K (by omega))
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hk hk)
    refine le_trans (Nat.div_mul_le_self _ _) ((Nat.mul_self_le_mul_self h).trans ?_)
    change K * (2*l) * (K * (2*l)) ≤ 4*l*l*(K*K)
    exact le_of_eq (by ring)

variable {V : Type} {v : V} {P : Finset (List V)} {T t n l : ℕ}

theorem averaging (many : P.Nonempty) (scale : 8*n ≤ 4^l) (time : t ≤ T)
    (bound : ∀ S : ℕ → V × V, 4^l * (P.filter (Success v l T S)).card ≤ 2*n*P.card)
    (k : ℕ) (plans : Fin k → ℕ → V × V) :
    ∃ p ∈ P, 4 * (univ.filter (fun i => Success v l t (plans i) p)).card ≤ k := by
  have per (i : Fin k) : 4 * (P.filter (Success v l t (plans i))).card ≤ P.card := by
    have le : P.filter (Success v l t (plans i)) ⊆ P.filter (Success v l T (plans i)) := by
      intro p hp
      obtain ⟨mem,j,hj,val⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem,j,hj.trans time,val⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^l by exact pow_pos (by decide) _)
    calc
      _ = 4 * (4^l * (P.filter (Success v l t (plans i))).card) := by ring
      _ ≤ 4 * (2*n*P.card) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (card_le_card le)).trans (bound (plans i)))
      _ = 8*n*P.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ scale
  refine exists_le_of_sum_le many ?_
  have eq (p : List V) :
      (univ.filter (fun i => Success v l t (plans i) p)).card =
        ∑ i, if Success v l t (plans i) p then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp_rw [eq]
  rw [← mul_sum,sum_comm,mul_sum]
  have h := sum_le_sum (s := univ) (fun i _ => per i)
  simpa only [sum_boole,Nat.cast_id,sum_const_nat (fun _ _ => rfl),card_univ,
    Fintype.card_fin,Nat.mul_comm P.card k] using h

/-- All sufficiently large n, a simple n-vertex core with 131072 n arcs
and one extra source with n arcs. Even after all source offers are given,
some test defeats at least three quarters of an arbitrary multiset of fixed
schedules within floor(n²/C) relaxation steps. -/
theorem sparse_lower_bound :
    ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      ∃ (l : ℕ) (v : Fin n) (g : Arcs (Fin n)) (P : Finset (List (Fin n))),
        (∀ x, (x,x) ∉ g) ∧ g.card = n*131072 ∧ 32768^l ≤ P.card ∧
        (∀ p ∈ P, p.length = l+1 ∧ p.Nodup ∧ p.IsChain (arc g) ∧
          Trip g (readAt v p) l (readAt v p l) (l+1) ∧
          ∀ z, Trip g (readAt v p) l (readAt v p l) z → l+1 ≤ z) ∧
        ∀ k : ℕ, ∀ plans : Fin k → ℕ → Fin n × Fin n,
          ∃ p ∈ P, 4 * (univ.filter
            (fun i => Success v l (n*n/C) (plans i) p)).card ≤ k := by
  obtain ⟨K,hk,all⟩ := quadratic
  refine ⟨K*K,8*K*K,Nat.mul_pos hk hk,?_⟩
  intro n hn
  have le : K ≤ n := (show K ≤ 8*K*K by nlinarith).trans hn
  obtain ⟨v,g,P,loops,edges,num,paths,limit⟩ := all n le
  have est := estimates hk hn
  have pos : 0 < P.card := lt_of_lt_of_le (pow_pos (by decide) _) num
  exact ⟨n/K,v,g,P,loops,edges,num,paths,averaging (card_pos.mp pos) est.1 est.2 limit⟩

#print axioms estimates
#print axioms averaging
#print axioms sparse_lower_bound
end
end SparseWords
