import SmithCostBound
import SmithOrbit

/-! Independent product competitors for the finite-place Smith cost.
The ambient grouped orbit itself permits arbitrary mixed changes of basis. -/
namespace SmithGauge
open Matrix SmithReductionSpectrum Finset
open scoped NNReal Kronecker
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem power_reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) (p : ℝ) (M : Matrix I I K) :
    power v p (M.submatrix e e) = power v p M := by
  obtain ⟨d,h⟩ := exists_presentation v M
  have he : Presents v (M.submatrix e e) (d ∘ e) := by
    obtain ⟨A,B,⟨U,hu⟩,⟨W,hw⟩,rfl⟩ := h
    refine ⟨A.submatrix e e,B.submatrix e e,⟨U.submatrix e e,?_⟩,⟨W.submatrix e e,?_⟩,?_⟩
    · rw [submatrix_mul_equiv,hu,submatrix_one_equiv]
    · rw [submatrix_mul_equiv,hw,submatrix_one_equiv]
    · rw [← submatrix_diagonal_equiv, ← submatrix_map, ← submatrix_map,
        submatrix_mul_equiv,submatrix_mul_equiv]
  rw [power_presented v p _ _ he, power_presented v p _ _ h]
  exact Equiv.sum_comp e (fun i => (v (d i) : ℝ)^p)

variable {m n : ℕ}

def join (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m*n)) (Fin (m*n)) K :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem join_mul (A X : Matrix (Fin m) (Fin m) K) (B Y : Matrix (Fin n) (Fin n) K) :
    join A B * join X Y = join (A*X) (B*Y) := by
  unfold join
  rw [submatrix_mul_equiv, mul_kronecker_mul]

def joint (G : Gauge K m) (H : Gauge K n) : Gauge K (m*n) where
  val := join G.val H.val
  inv := join G.inv H.inv
  val_inv := by
    rw [join_mul,G.val_inv,H.val_inv,join,one_kronecker_one,submatrix_one_equiv]
  inv_val := by
    rw [join_mul,G.inv_val,H.inv_val,join,one_kronecker_one,submatrix_one_equiv]

theorem joint_pair (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (G U : Gauge K m) (H W : Gauge K n) :
    pair (join A B) (joint G H) (joint U W) = join (pair A G U) (pair B H W) := by
  unfold pair
  rw [← join_mul,← join_mul]
  rfl

theorem log_join (p : ℝ) (hp : 0 < p) (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (ha : A ≠ 0) (hb : B ≠ 0) :
    logCost v p (join A B) = logCost v p A + logCost v p B := by
  unfold logCost join
  rw [power_reindex, power_kronecker,
    Real.log_mul ((power_pos_iff v p hp A).mpr ha).ne' ((power_pos_iff v p hp B).mpr hb).ne',
    add_div]

section localData
variable {D : Type*} (r s : D → ℕ)

/-- Independent splitting of one mixed label on every index. -/
def splitLabels : ((i : D) → Fin (r i * s i)) ≃
    ((i : D) → Fin (r i)) × ((i : D) → Fin (s i)) where
  toFun x := (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
  invFun x := fun i => finProdFinEquiv (x.1 i,x.2 i)
  left_inv x := by funext i; exact finProdFinEquiv.apply_symm_apply (x i)
  right_inv x := by simp

variable {P Q : Type*}

def joinTable (T : Slot P r → K) (U : Slot Q s → K)
    (x : Slot (P × Q) (fun d => r d * s d)) :=
  T (x.1.1,(splitLabels r s x.2).1) * U (x.1.2,(splitLabels r s x.2).2)

variable [Fintype D] [DecidableEq D]
theorem act_join (G : ∀ i, Gauge K (r i)) (H : ∀ i, Gauge K (s i))
    (T : Slot P r → K) (U : Slot Q s → K) :
    act (fun i => joint (G i) (H i)) (joinTable r s T U) =
      joinTable r s (act G T) (act H U) := by
  funext x
  unfold act joinTable
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (splitLabels r s)
  intro y
  simp only [joint,join,submatrix_apply, kroneckerMap_apply,prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

omit [DecidableEq D] in
theorem vertex_join [Fintype P] [Fintype Q] (T : Slot P r → K) (U : Slot Q s → K)
    (ht : ∃ i, T i ≠ 0) (hu : ∃ i, U i ≠ 0) :
    vertex v (joinTable r s T U) = vertex v T + vertex v U := by
  classical
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hu
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => v (T i)) ⟨i,mem_univ _⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => v (U i)) ⟨j,mem_univ _⟩
  have hpa := (v.pos_iff.mpr hi).trans_le (ha i (mem_univ _))
  have hpb := (v.pos_iff.mpr hj).trans_le (hb j (mem_univ _))
  let c : Slot (P × Q) (fun d => r d * s d) := ((a.1,b.1),(splitLabels r s).symm (a.2,b.2))
  have he : v (joinTable r s T U c) = v (T a)*v (U b) := by
    simp [c,joinTable]
  rw [vertex_of_max v T a hpa (fun i => ha i (mem_univ _)),
      vertex_of_max v U b hpb (fun i => hb i (mem_univ _)),
      vertex_of_max v _ c (he.symm ▸ mul_pos hpa hpb) ?_,he, NNReal.coe_mul,
      Real.log_mul (NNReal.coe_pos.mpr hpa).ne' (NNReal.coe_pos.mpr hpb).ne']
  intro x
  rw [he,joinTable,map_mul]
  exact mul_le_mul' (ha _ (mem_univ _)) (hb _ (mem_univ _))

end localData

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (owner : Half E → V) (r s : E → ℕ) (p : E → ℝ)
  {P Q : V → Type*} (T : Tables K owner r P) (U : Tables K owner s Q)
  (M : Bonds K r) (N : Bonds K s)

def joinTables : Tables K owner (r*s) (fun x => P x × Q x) :=
  fun x => joinTable (Width owner r x) (Width owner s x) (T x) (U x)

def joinBonds : Bonds K (r*s) := fun e => join (M e) (N e)

def joinMoves (G : Moves K r) (H : Moves K s) : Moves K (r*s) := fun h => joint (G h) (H h)

omit [DecidableEq V] in
theorem evaluate_join (a : ∀ x, P x) (b : ∀ x, Q x) :
    evaluate owner (r*s) (joinTables owner r s T U) (joinBonds r s M N) (fun x => (a x,b x)) =
      evaluate owner r T M a * evaluate owner s U N b := by
  unfold evaluate
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (splitLabels (fun h : Half E => r h.1) (fun h => s h.1))
  intro σ
  simp only [joinTables,joinTable,joinBonds,join,submatrix_apply,kroneckerMap_apply,
    prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

omit [DecidableEq V] in
theorem nonzero_data (a : ∀ x, P x) (h : evaluate owner r T M a ≠ 0) :
    (∀ x, ∃ i, T x i ≠ 0) ∧ (∀ e, M e ≠ 0) := by
  constructor
  · intro x
    by_contra! hz
    refine h (sum_eq_zero fun σ _ => ?_)
    rw [prod_eq_zero (mem_univ x) (hz _),zero_mul]
  · intro e he
    refine h (sum_eq_zero fun σ _ => ?_)
    rw [prod_eq_zero (mem_univ e) (by rw [he]; rfl),mul_zero]

theorem pair_ne {A : Matrix (Fin m) (Fin m) K} (ha : A ≠ 0) (G H : Gauge K m) :
    pair A G H ≠ 0 := by
  intro he
  have ht := pair_mul A G⁻¹ H⁻¹ G H
  rw [inv_mul_cancel,inv_mul_cancel,he] at ht
  simp [pair] at ht
  exact ha ht

variable [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]

/-- Product gauges have exactly additive cost. No minimizing gauge
is required and the starting bonds can be singular. -/
theorem cost_join (hp : ∀ e, 0 < p e) (a : ∀ x, P x) (b : ∀ x, Q x)
    (ht : evaluate owner r T M a ≠ 0) (hu : evaluate owner s U N b ≠ 0)
    (G : Moves K r) (H : Moves K s) :
    cost v owner (r*s) p (joinTables owner r s T U) (joinBonds r s M N) (joinMoves r s G H)
      = cost v owner r p T M G + cost v owner s p U N H := by
  obtain ⟨htx,hm⟩ := nonzero_data owner r T M a ht
  obtain ⟨hux,hn⟩ := nonzero_data owner s U N b hu
  unfold cost
  rw [add_add_add_comm (∑ x, vertex v (move owner r T G x)), ← sum_add_distrib,
    ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro x _
    unfold move joinTables joinMoves
    rw [act_join]
    exact vertex_join v _ _ _ _ (act_nonzero _ (htx x)) (act_nonzero _ (hux x))
  · intro e _
    unfold joinBonds joinMoves
    rw [joint_pair]
    exact log_join v _ (hp e) _ _ (pair_ne (hm e) _ _) (pair_ne (hn e) _ _)


/-- The infimum over all grouped gauges, even ones mixing the two
index sets, cannot exceed the sum of the two separate infima. -/
theorem orbitInf_join_le (hp : ∀ e, 0 < p e) (a : ∀ x, P x) (b : ∀ x, Q x)
    (ht : evaluate owner r T M a ≠ 0) (hu : evaluate owner s U N b ≠ 0) :
    orbitInf v owner (r*s) p (joinTables owner r s T U) (joinBonds r s M N) ≤
      orbitInf v owner r p T M + orbitInf v owner s p U N := by
  have hw := (evaluate_join owner r s T U M N a b).trans_ne (mul_ne_zero ht hu)
  have hl := cost_bddBelow v owner (r*s) p _ _ hp _ hw
  unfold orbitInf
  apply sub_le_iff_le_add.mp
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨G,rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  apply sub_le_iff_le_add.mp
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨H,rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← cost_join v owner r s p T U M N hp a b ht hu G H]
  exact csInf_le hl (Set.mem_range_self _)

/-- Test whether a particular independent pair of gauges achieves the
mixed infimum. The star competitors are arbitrary grouped gauges. -/
theorem join_optimal_iff (hp : ∀ e, 0 < p e) (a : ∀ x, P x) (b : ∀ x, Q x)
    (ht : evaluate owner r T M a ≠ 0) (hu : evaluate owner s U N b ≠ 0)
    (hv : DivisibleLengths v) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (hn : ∀ e, 0 < r e * s e) (hd : ∀ e, (join (M e) (N e)).det ≠ 0)
    (G : Moves K r) (H : Moves K s) :
    let T' := joinTables owner r s T U
    let B' := joinBonds r s M N
    let F := joinMoves r s G H
    orbitInf v owner (r*s) p T' B' = cost v owner r p T M G + cost v owner s p U N H ↔
      ∀ x L, star v owner (r*s) p (move owner (r*s) T' F) (moveBonds (r*s) B' F) 1 x ≤
        star v owner (r*s) p (move owner (r*s) T' F) (moveBonds (r*s) B' F) L x := by
  dsimp only
  have hw := (evaluate_join owner r s T U M N a b).trans_ne (mul_ne_zero ht hu)
  have ht' := (nonzero_data owner (r*s) _ _ _ hw).1
  rw [← cost_join v owner r s p T U M N hp a b ht hu G H,
    ← optimal_move_iff v owner (r*s) p (joinTables owner r s T U) (joinBonds r s M N)
      (joinMoves r s G H) hv ht' hd hn hp hne]
  have h := fun L => (orbitInf_bounds v owner (r*s) p _ _ hp _ hw L).2
  constructor
  · intro he L
    rw [← he]
    exact h L
  · exact fun hmin => le_antisymm (h _) (le_csInf (Set.range_nonempty _)
      (Set.forall_mem_range.mpr hmin))

/-- With attained individual minima, the reverse inequality is
equivalent to checking one vertex of the product at a time. This
criterion still quantifies over all changes in each grouped space. -/
theorem product_iff_stars (hp : ∀ e, 0 < p e) (a : ∀ x, P x) (b : ∀ x, Q x)
    (ht : evaluate owner r T M a ≠ 0) (hu : evaluate owner s U N b ≠ 0)
    (hv : DivisibleLengths v) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (hr : ∀ e, 0 < r e) (hs : ∀ e, 0 < s e)
    (hm : ∀ e, (M e).det ≠ 0) (hn : ∀ e, (N e).det ≠ 0)
    (G : Moves K r) (H : Moves K s)
    (hg : ∀ X, cost v owner r p T M G ≤ cost v owner r p T M X)
    (hh : ∀ X, cost v owner s p U N H ≤ cost v owner s p U N X) :
    let T' := joinTables owner r s T U
    let B' := joinBonds r s M N
    let F := joinMoves r s G H
    orbitInf v owner (r*s) p T' B' = orbitInf v owner r p T M + orbitInf v owner s p U N ↔
      ∀ x L, star v owner (r*s) p (move owner (r*s) T' F) (moveBonds (r*s) B' F) 1 x ≤
        star v owner (r*s) p (move owner (r*s) T' F) (moveBonds (r*s) B' F) L x := by
  have he : orbitInf v owner r p T M = cost v owner r p T M G :=
    le_antisymm (orbitInf_bounds v owner r p T M hp a ht G).2
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hg))
  have hf : orbitInf v owner s p U N = cost v owner s p U N H :=
    le_antisymm (orbitInf_bounds v owner s p U N hp b hu H).2
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hh))
  have hd (e : E) : (join (M e) (N e)).det ≠ 0 := by
    obtain ⟨A,hA⟩ := (Matrix.isUnit_iff_isUnit_det (M e)).mpr (isUnit_iff_ne_zero.mpr (hm e))
    obtain ⟨B,hB⟩ := (Matrix.isUnit_iff_isUnit_det (N e)).mpr (isUnit_iff_ne_zero.mpr (hn e))
    rw [← hA,← hB]
    exact det_ne_zero_of_left_inverse (joint A B).inv_val
  rw [he,hf]
  exact join_optimal_iff v owner r s p T U M N hp a b ht hu hv hne
    (fun e => Nat.mul_pos (hr e) (hs e)) hd G H

/-- Subadditivity over the finite stages of a common algebraic
extension. The two infima on the right can use different fields. -/
theorem finite_join_le {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (w : Valuation L ℝ≥0) (hp : ∀ e, 0 < p e) (a : ∀ x, P x) (b : ∀ x, Q x)
    (ht : evaluate owner r T M a ≠ 0) (hu : evaluate owner s U N b ≠ 0) :
    (⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner (r*s) p
      (joinTables owner r s T U) (joinBonds r s M N) F.val))) ≤
      (⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner r p T M F.val))) +
      (⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner s p U N F.val))) := by
  let φ := algebraMap K L
  have hw := (evaluate_join owner r s T U M N a b).trans_ne (mul_ne_zero ht hu)
  have he : mapTables φ owner (r*s) (joinTables owner r s T U) =
      joinTables owner r s (mapTables φ owner r T) (mapTables φ owner s U) := by
    funext x i
    exact map_mul φ _ _
  have hf : mapBonds φ (r*s) (joinBonds r s M N) =
      joinBonds r s (mapBonds φ r M) (mapBonds φ s N) := by
    funext e
    ext i j
    exact map_mul φ _ _
  rw [← orbitInf_stages owner (r*s) p _ _ w hp _ hw,
    ← orbitInf_stages owner r p T M w hp a ht, ← orbitInf_stages owner s p U N w hp b hu,
    he,hf]
  apply orbitInf_join_le w owner r s p _ _ _ _ hp a b
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ φ.injective).mpr ht
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ φ.injective).mpr hu

#print axioms finite_join_le
#print axioms product_iff_stars
#print axioms power_reindex
#print axioms act_join
#print axioms evaluate_join
#print axioms cost_join
#print axioms orbitInf_join_le
#print axioms join_optimal_iff
end
end SmithGauge
