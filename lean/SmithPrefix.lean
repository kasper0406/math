import SmithReduction
namespace SmithPrefix
open Finset
open scoped NNReal
noncomputable section

variable {n k : ℕ}

/-- The first k coordinates in a list of length n. -/
def front (h : k ≤ n) : Set.powersetCard (Fin n) k :=
  ⟨univ.map (Fin.castLEEmb h), by change (univ.map _).card = k; rw [card_map,card_fin]⟩

@[simp]
theorem mem_front (h : k ≤ n) (i : Fin n) : i ∈ (front h).val ↔ i.val < k := by
  change i ∈ univ.map (Fin.castLEEmb h) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val,hi⟩,mem_univ _,rfl⟩

/-- The j-th selected position cannot precede position j. -/
theorem emb_bound (h : k ≤ n) (e : Fin k ↪o Fin n) (j : Fin k) :
    Fin.castLEEmb h j ≤ e j := by
  change j.val ≤ (e j).val
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (e i.castSucc).val < (e i.succ).val :=
        e.strictMono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (ih.trans_lt hlt)

variable {K : Type*} [Field K]

/-- Every k-fold product of Smith numbers is bounded by the initial one,
including ties. Zero entries are allowed. -/
theorem best' (v : Valuation K ℝ≥0) (d : Fin n → K)
    (hs : Antitone (fun i => v (d i))) (h : k ≤ n) (s : Set.powersetCard (Fin n) k) :
    v (∏ i ∈ s.val, d i) ≤ v (∏ i ∈ (front h).val, d i) := by
  let e := s.val.orderEmbOfFin (show s.val.card = k from s.property)
  have he : univ.map e.toEmbedding = s.val := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact orderEmbOfFin_mem _ _ _
    · rw [card_map, card_fin]
      exact (show s.val.card = k from s.property).le
  change v (∏ i ∈ s.val, d i) ≤ v (∏ i ∈ univ.map (Fin.castLEEmb h), d i)
  rw [← he, prod_map, prod_map, map_prod, map_prod]
  exact prod_le_prod fun i _ => hs (emb_bound h e i)

theorem best (v : Valuation K ℝ≥0) (d : Fin n → K) (_hd : ∀ i, d i ≠ 0)
    (hs : Antitone (fun i => v (d i))) (h : k ≤ n) (s : Set.powersetCard (Fin n) k) :
    v (∏ i ∈ s.val, d i) ≤ v (∏ i ∈ (front h).val, d i) :=
  best' v d hs h s

#print axioms mem_front
#print axioms best
end
end SmithPrefix
