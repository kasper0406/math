import SmithGaugeFinite

/-! Evaluation of a network in fixed coordinates and its invariance under
independent invertible changes of coordinates at every half-edge. -/
namespace SmithGauge
open Finset Matrix
noncomputable section

variable {K V E : Type*} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Label (r : E → ℕ) := (h : Half E) → Fin (r h.1)

variable (owner : Half E → V) (r : E → ℕ) {Q : V → Type*}
    (T : Tables K owner r Q) (M : Bonds K r)

/-- Each half-edge label is summed once. The endpoint labels of an edge
are paired using the entries in the corresponding bonding matrix. -/
def evaluate (a : ∀ x, Q x) :=
  ∑ σ : Label r, (∏ x, T x (a x,fun h => σ h.val)) *
    ∏ e, M e (σ (e,false)) (σ (e,true))

omit [DecidableEq V] in
theorem map_evaluate {L : Type*} [Field L] (φ : K →+* L) (a : ∀ x,Q x) :
    evaluate owner r (mapTables φ owner r T) (mapBonds φ r M) a = φ (evaluate owner r T M a) := by
  simp only [evaluate,mapTables,mapBonds,Function.comp_apply,Matrix.map_apply,
    map_sum,map_mul,map_prod]

/-- Regroup the half-edge labels according to the incident vertex. -/
def byVertex : Label r ≃ ((x : V) → (h : Ends owner x) → Fin (r h.val.1)) where
  toFun σ _ h := σ h.val
  invFun y h := y (owner h) ⟨h,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext x h
    obtain ⟨h,rfl⟩ := h
    rfl

/-- Regroup the same labels by edges. -/
def byEdge : Label r ≃ ((e : E) → Fin (r e) × Fin (r e)) where
  toFun σ e := (σ (e,false),σ (e,true))
  invFun y h := if h.2 then (y h.1).2 else (y h.1).1
  left_inv σ := by
    funext h
    obtain ⟨e,b⟩ := h
    cases b <;> rfl
  right_inv _ := rfl

theorem expand_vertices (G : Moves K r) (a : ∀ x, Q x) (σ : Label r) :
    (∏ x, move owner r T G x (a x,fun h => σ h.val)) =
    ∑ τ : Label r, (∏ h, (G h).val (σ h) (τ h)) *
      ∏ x, T x (a x,fun h => τ h.val) := by
  let f (x : V) (y : (h : Ends owner x) → Fin (r h.val.1)) :=
    (∏ h : Ends owner x, (G h.val).val (σ h.val) (y h)) * T x (a x,y)
  change (∏ x, ∑ y, f x y) = _
  rw [Fintype.prod_sum, ← Equiv.sum_comp (byVertex owner r) (fun y => ∏ x, f x (y x))]
  apply sum_congr rfl
  intro τ _
  unfold f
  rw [prod_mul_distrib]
  have hg := Equiv.prod_comp (Equiv.sigmaFiberEquiv owner)
    (fun h => (G h).val (σ h) (τ h))
  rw [Fintype.prod_sigma] at hg
  rw [← hg]
  rfl

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cancel_pair {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (G H : Gauge K n) (i j : Fin n) :
    (∑ z : Fin n × Fin n, (H.val z.2 j * G.val z.1 i) * pair X G H z.1 z.2) = X i j := by
  have he : G.valᵀ * (pair X G H * H.val) = X := by
    rw [pair,Matrix.mul_assoc, H.inv_val, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, G.inv_val, Matrix.transpose_one, Matrix.one_mul]
  have hw := congrArg (fun A => A i j) he
  rw [Fintype.sum_prod_type, ← hw]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  exact by ring

omit [Fintype V] [DecidableEq V] in
theorem cancel_edges (G : Moves K r) (τ : Label r) :
    (∑ σ : Label r, (∏ h, (G h).val (σ h) (τ h)) *
      ∏ e, pair (M e) (G (e,false)) (G (e,true)) (σ (e,false)) (σ (e,true))) =
      ∏ e, M e (τ (e,false)) (τ (e,true)) := by
  let f (e : E) (z : Fin (r e) × Fin (r e)) :=
    ((G (e,true)).val z.2 (τ (e,true)) * (G (e,false)).val z.1 (τ (e,false))) *
      pair (M e) (G (e,false)) (G (e,true)) z.1 z.2
  have he (e : E) : (∑ z, f e z) = M e (τ (e,false)) (τ (e,true)) :=
    cancel_pair (M e) (G (e,false)) (G (e,true)) _ _
  simp_rw [← he]
  rw [Fintype.prod_sum,← Equiv.sum_comp (byEdge r) (fun y => ∏ e, f e (y e))]
  apply sum_congr rfl
  intro σ _
  unfold f
  rw [prod_mul_distrib,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rfl

theorem evaluate_gauge (G : Moves K r) (a : ∀ x, Q x) :
    evaluate owner r (move owner r T G)
      (fun e => pair (M e) (G (e,false)) (G (e,true))) a =
      evaluate owner r T M a := by
  unfold evaluate
  simp_rw [expand_vertices owner r T G a,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [← cancel_edges r M G τ,Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  exact by ring

#print axioms map_evaluate
#print axioms expand_vertices
#print axioms cancel_pair
#print axioms cancel_edges
#print axioms evaluate_gauge
end
end SmithGauge
