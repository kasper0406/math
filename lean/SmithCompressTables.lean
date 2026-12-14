import SmithCompressBonds

/-! Move the rectangular factors of every reduced bond to the incident
vertices. All bounds apply also to vertices of arbitrary degree. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

abbrev Inserts (K : Type) (r s : E → ℕ) :=
  (h : Half E) → Matrix (Fin (r h.1)) (Fin (s h.1)) K

variable (s : E → ℕ) (U : Inserts K r s) (Z : Bonds K s)

def squeeze (x : V) (a : Slot (Q x) (Width owner s x)) :=
  ∑ y : ∀ h : Ends owner x, Fin (r h.val.1),
    (∏ h : Ends owner x, U h.val (y h) (a.2 h)) * T x (a.1,y)

def outerBonds : Bonds K r :=
  fun e => U (e,false) * Z e * (U (e,true))ᵀ

omit [∀ x, Fintype (Q x)] in
theorem expand_squeeze (a : ∀ x, Q x) (σ : Label s) :
    (∏ x, squeeze owner r T s U x (a x,fun h => σ h.val)) =
    ∑ τ : Label r, (∏ h, U h (τ h) (σ h)) *
      ∏ x, T x (a x,fun h => τ h.val) := by
  let f (x : V) (y : (h : Ends owner x) → Fin (r h.val.1)) :=
    (∏ h : Ends owner x, U h.val (y h) (σ h.val)) * T x (a x,y)
  change (∏ x, ∑ y, f x y) = _
  rw [Fintype.prod_sum, ← Equiv.sum_comp (byVertex owner r) (fun y => ∏ x, f x (y x))]
  apply sum_congr rfl
  intro τ _
  unfold f
  rw [prod_mul_distrib]
  have hg := Equiv.prod_comp (Equiv.sigmaFiberEquiv owner)
    (fun h => U h (τ h) (σ h))
  rw [Fintype.prod_sigma] at hg
  rw [← hg]
  rfl

theorem outer_expand (τ : Label r) :
    (∑ σ : Label s, (∏ h, U h (τ h) (σ h)) *
      ∏ e, Z e (σ (e,false)) (σ (e,true))) =
      ∏ e, outerBonds r s U Z e (τ (e,false)) (τ (e,true)) := by
  let f (e : E) (z : Fin (s e) × Fin (s e)) :=
    (U (e,true) (τ (e,true)) z.2 * U (e,false) (τ (e,false)) z.1) * Z e z.1 z.2
  have he (e : E) : (∑ z, f e z) = outerBonds r s U Z e (τ (e,false)) (τ (e,true)) := by
    rw [Fintype.sum_prod_type,outerBonds,Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f
    ring
  simp_rw [← he]
  rw [Fintype.prod_sum,← Equiv.sum_comp (byEdge s) (fun y => ∏ e, f e (y e))]
  apply sum_congr rfl
  intro σ _
  unfold f
  rw [prod_mul_distrib,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rfl

omit [∀ x, Fintype (Q x)] in
theorem evaluate_squeeze :
    evaluate owner s (squeeze owner r T s U) Z = evaluate owner r T (outerBonds r s U Z) := by
  funext a
  unfold evaluate
  simp_rw [expand_squeeze owner r T s U a,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [← outer_expand r s U Z τ,Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

omit [Fintype V] in
theorem squeeze_le (hu : ∀ h i j, v (U h i j) ≤ 1) (x : V)
    (ht : ∃ i, squeeze owner r T s U x i ≠ 0) :
    vertex v (squeeze owner r T s U x) ≤ vertex v (T x) := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun j => v (squeeze owner r T s U x j))
    ⟨a,mem_univ _⟩
  have hq := (v.pos_iff.mpr ha).trans_le (hb a (mem_univ _))
  rw [vertex_of_max v _ b hq (fun j => hb j (mem_univ _)),
    Real.log_le_iff_le_exp (NNReal.coe_pos.mpr hq)]
  apply sum_bound v _ _ (Real.exp_pos _).le
  intro y
  rw [map_mul,map_prod]
  exact (NNReal.coe_le_coe.mpr (mul_le_of_le_one_left zero_le
    (Finset.prod_le_one (fun i _ => hu _ _ _)))).trans (vertex_entry v _ _)

omit [∀ x, Fintype (Q x)] in
theorem identity_cost :
    cost v owner r p T M 1 = (∑ x, vertex v (T x)) + ∑ e, logCost v (p e) (M e) := by
  have he (e) : pair (M e) 1 1 = M e := by
    change (1 : Matrix (Fin (r e)) (Fin (r e)) K)ᵀ * M e * 1 = _
    simp
  simp only [cost,move,Pi.one_apply,act_one,he]

/-- One compression is valid for every choice of positive powers, even
if the edge powers are chosen after the compression. -/
theorem squeeze_cost (hu : ∀ h i j, v (U h i j) ≤ 1)
    (hz : ∀ e a, 0 < a → power v a (Z e) ≤ power v a (M e))
    (i : ∀ x, Q x) (hi : evaluate owner s (squeeze owner r T s U) Z i ≠ 0)
    (hp : ∀ e, 0 < p e) :
    cost v owner s p (squeeze owner r T s U) Z 1 ≤ cost v owner r p T M 1 := by
  obtain ⟨ht,hm⟩ := nonzero_data owner s (squeeze owner r T s U) Z i hi
  rw [identity_cost,identity_cost]
  refine add_le_add (sum_le_sum fun x _ => squeeze_le v owner r T s U hu x (ht x))
    (sum_le_sum fun e _ => ?_)
  exact div_le_div_of_nonneg_right (Real.log_le_log
    ((power_pos_iff v (p e) (hp e) _).mpr (hm e)) (hz e _ (hp e))) (hp e).le

end
end SmithGauge
