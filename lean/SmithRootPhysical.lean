import SmithRootW

/-! Independent rectangular contractions on the physical indices are
monotone for the full price. Integral inverses yield exact equality. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q P : V → Type} [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)]
    (U : ∀ x, Matrix (P x) (Q x) K) (F : (∀ x,Q x) → K)

def physicalMap (U : ∀ x, Matrix (P x) (Q x) K) (F : (∀ x,Q x) → K) (i : ∀ x,P x) :=
  ∑ j : ∀ x,Q x, (∏ x, U x (i x) (j x)) * F j

def physicalTables (T : Tables K owner r Q) : Tables K owner r P :=
  fun x i => ∑ j, U x i.1 j * T x (j,i.2)

omit [∀ x, Fintype (P x)] in
theorem physical_contraction (T : Tables K owner r Q) (M : Bonds K r) :
    evaluate owner r (physicalTables owner r U T) M =
      physicalMap U (evaluate owner r T M) := by
  funext i
  simp only [evaluate,physicalTables,Fintype.prod_sum,prod_mul_distrib,sum_mul,physicalMap,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

omit [Fintype V] in
theorem physical_vertex (T : Tables K owner r Q)
    (hu : ∀ x i j, v (U x i j) ≤ 1) (x : V)
    (hn : ∃ i, physicalTables owner r U T x i ≠ 0) :
    vertex v (physicalTables owner r U T x) ≤ vertex v (T x) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨y,_,hy⟩ := exists_max_image univ
    (fun j => v (physicalTables owner r U T x j)) ⟨i,mem_univ _⟩
  have hp := (v.pos_iff.mpr hi).trans_le (hy i (mem_univ _))
  rw [vertex_of_max v _ y hp (fun j => hy j (mem_univ _)),Real.log_le_iff_le_exp
    (NNReal.coe_pos.mpr hp)]
  refine sum_bound v _ _ (Real.exp_pos _).le fun j => ?_
  rw [map_mul,NNReal.coe_mul]
  exact (mul_le_of_le_one_left (by positivity) (NNReal.coe_le_one.mpr (hu x _ _))).trans
    (vertex_entry v _ (j,y.2))

theorem TreeIncidence.physical_le (h : TreeIncidence owner)
    (hp : ∀ e, 0 < p e) (hu : ∀ x i j, v (U x i j) ≤ 1)
    (i : ∀ x,P x) (hi : physicalMap U F i ≠ 0) :
    treeInf v owner p (physicalMap U F) ≤ treeInf v owner p F := by
  obtain ⟨s,S,N,hs⟩ := h.realize owner F
  apply le_csInf (show (allValues v owner p F).Nonempty from ⟨_,s,S,N,hs,rfl⟩)
  rintro _ ⟨t,A,M,rfl,rfl⟩
  have he := physical_contraction owner t U A M
  refine (treeInf_le_cost v owner t p _ _ _ hp i hi he).trans ?_
  have hn := (nonzero_data owner t _ M i ((congrFun he i).trans_ne hi)).1
  unfold cost
  apply add_le_add_left
  refine sum_le_sum fun x _ => ?_
  change vertex v (act (fun _ => 1) _) ≤ vertex v (act (fun _ => 1) _)
  rw [act_one,act_one]
  exact physical_vertex v _ _ _ _ hu x (hn x)

theorem TreeIncidence.physical_price (h : TreeIncidence owner)
    (hu : ∀ x i j, v (U x i j) ≤ 1)
    (w : E → ℝ) (l : ℝ) (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalMap U F) w l ≤ treePrice v owner F w l := by
  by_cases hn : physicalMap U F = 0
  · rw [hn,treePrice_zero]; exact bot_le
  have hf : F ≠ 0 := by
    rintro rfl
    apply hn
    ext; simp [physicalMap]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  rw [treePrice_nonzero _ _ _ _ _ hn,treePrice_nonzero _ _ _ _ _ hf,WithBot.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (h.physical_le v owner _ U F
    (fun e => div_pos hl (hw e)) hu i hi) hl.le

theorem physical_inverse (W : ∀ x, Matrix (Q x) (P x) K) [∀ x, DecidableEq (Q x)]
    (h : ∀ x, W x * U x = 1) : physicalMap W (physicalMap U F) = F := by
  funext i
  simp only [physicalMap,mul_sum,← mul_assoc,← prod_mul_distrib]
  rw [sum_comm,sum_eq_single i]
  · rw [← sum_mul,← Fintype.prod_sum (fun x k => W x (i x) k * U x k (i x))]
    change (∏ x, (W x * U x) (i x) (i x)) * F i = _
    simp [h]
  · intro j _ hj
    rw [← sum_mul,← Fintype.prod_sum (fun x k => W x (i x) k * U x k (j x))]
    change (∏ x, (W x * U x) (i x) (j x)) * F j = _
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hj
    rw [prod_eq_zero (mem_univ x) (by rw [h];exact one_apply_ne hx.symm),zero_mul]
  simp

theorem TreeIncidence.physical_iso (h : TreeIncidence owner)
    (W : ∀ x, Matrix (Q x) (P x) K) [∀ x, DecidableEq (Q x)]
    (hinv : ∀ x, W x * U x = 1)
    (hu : ∀ x i j, v (U x i j) ≤ 1) (hw' : ∀ x i j, v (W x i j) ≤ 1)
    (w : E → ℝ) (l : ℝ) (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalMap U F) w l = treePrice v owner F w l := by
  refine le_antisymm (h.physical_price v owner U F hu w l hw hl) ?_
  simpa only [physical_inverse U F W hinv] using
    h.physical_price v owner W (physicalMap U F) hw' w l hw hl

#print axioms TreeIncidence.physical_price
#print axioms TreeIncidence.physical_iso
end
end SmithGauge
