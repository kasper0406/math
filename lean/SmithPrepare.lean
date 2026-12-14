import SmithCertifiedIff

/-! Preparation of a fixed network at an arbitrary point of its orbit.
Every bond is diagonalized by integral isometries and each nonzero table
is normalized by one scalar. The cost comparison is exact on the full orbit. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem diagonalize {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0) :
    ∃ (U V : Gauge v.valuationSubring n) (d : Fin n → K), (∀ i, d i ≠ 0) ∧
      pair M (iso v U) (iso v V) = diagonal d := by
  obtain ⟨d,A,B,hd,_,⟨L,hl⟩,⟨R,hr⟩,he⟩ := SmithReductionSort.exists_sorted v M hm
  let U : Gauge v.valuationSubring n := ⟨Aᵀ,Lᵀ,
    by rw [← transpose_mul,hl,transpose_one],
    by rw [← transpose_mul,mul_eq_one_comm.mp hl,transpose_one]⟩
  let V : Gauge v.valuationSubring n := ⟨B,R,hr,mul_eq_one_comm.mp hr⟩
  refine ⟨U,V,d,hd,?_⟩
  have ha : (iso v U).valᵀ = A.map v.valuationSubring.subtype := by
    change (Aᵀ.map v.valuationSubring.subtype)ᵀ = _
    rw [transpose_map,transpose_transpose]
  have hb : (iso v V).val = B.map v.valuationSubring.subtype := rfl
  rw [pair,he,← ha,← hb,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,
    Units.val_inv,transpose_one,Matrix.one_mul, Matrix.mul_assoc,Units.val_inv,Matrix.mul_one]

theorem make_law {n : ℕ} (a : ℝ) (d : Fin n → K) (hn : 0 < n) (hd : ∀ i, d i ≠ 0) :
    ∃ p, Gibbs v a d p := by
  let z (i : Fin n) := (v (d i) : ℝ)^a
  have h : 0 < ∑ i, z i := sum_pos (fun i _ =>
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))) _) ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨⟨fun i => z i / ∑ j, z j,fun i => by unfold z; positivity,?_⟩,fun i => rfl⟩
  simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ h.ne']

section site
variable {L P : Type} [Fintype L] [DecidableEq L] [Fintype P] {r : L → ℕ}

theorem normalize_table (T : Slot P r → K) (ht : ∃ i, T i ≠ 0) :
    ∃ (S : Slot P r → v.valuationSubring) (c : K), c ≠ 0 ∧
      (∃ i, v (S i : K) = 1) ∧ T = fun i => c * castTable v S i := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun i => v (T i)) ⟨x,mem_univ _⟩
  have hp := (v.pos_iff.mpr hx).trans_le (hy x (mem_univ _))
  have hb (i : Slot P r) : T i / T y ∈ v.valuationSubring := by
    rw [v.mem_valuationSubring_iff,v.map_div,div_le_one₀ hp]
    exact hy i (mem_univ _)
  let S := fun i => (⟨T i / T y,hb i⟩ : v.valuationSubring)
  refine ⟨S,T y,v.pos_iff.mp hp,⟨y,?_⟩,?_⟩
  · change v (T y / T y) = 1
    rw [div_self (v.pos_iff.mp hp),map_one]
  · funext i
    change T i = T y * (T i / T y)
    field_simp [v.pos_iff.mp hp]

theorem scalar_vertex (T : Slot P r → K) (ht : ∃ i, T i ≠ 0) (c : K) (hc : c ≠ 0)
    (G : ∀ i, Gauge K (r i)) :
    vertex v (act G (fun i => c * T i)) = Real.log (v c) + vertex v (act G T) := by
  have he (i : Slot P r) : act G (fun i => c * T i) i = c * act G T i := by
    rw [act,act,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  obtain ⟨x,hx⟩ := act_nonzero G ht
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun i => v (act G T i)) ⟨x,mem_univ _⟩
  have hp := (v.pos_iff.mpr hx).trans_le (hy x (mem_univ _))
  have hu := v.pos_iff.mpr hc
  rw [vertex_of_max v (act G T) y hp (fun i => hy i (mem_univ _))]
  rw [vertex_of_max v _ y (by rw [he,map_mul];exact mul_pos hu hp)
    (fun i => by rw [he,he,map_mul,map_mul];exact mul_le_mul_right (hy i (mem_univ _)) _)]
  rw [he,map_mul,NNReal.coe_mul,Real.log_mul (NNReal.coe_pos.mpr hu).ne'
    (NNReal.coe_pos.mpr hp).ne']

end site

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) (a : E → ℝ)
    {P : V → Type} [∀ x, Fintype (P x)]
    (T : Tables K owner r P) (M : Bonds K r)

theorem prepare (ht : ∀ x, ∃ i, T x i ≠ 0) (hm : ∀ e, (M e).det ≠ 0)
    (hr : ∀ e, 0 < r e) :
    ∃ (H : Moves K r) (S : Tables v.valuationSubring owner r P)
      (d : ∀ e, Fin (r e) → K) (p : ∀ e, Price.Law (Fin (r e))) (c : V → K),
      (∀ e i, d e i ≠ 0) ∧ (∀ x, ∃ i, v (S x i : K) = 1) ∧
      (∀ e, Gibbs v (a e) (d e) (p e)) ∧ (∀ x, c x ≠ 0) ∧
      moveBonds r M H = diagBonds r d ∧
      move owner r T H = (fun x i => c x * ambient v owner r S x i) ∧
      cost v owner r a T M H = cost v owner r a T M 1 := by
  choose U V d hd he using fun e => diagonalize v (M e) (hm e)
  let W : Moves v.valuationSubring r := fun j => if j.2 then V j.1 else U j.1
  let H : Moves K r := fun j => iso v (W j)
  choose p hp using fun e => make_law v (a e) (d e) (hr e) (hd e)
  choose S c hc hs hT using fun x => normalize_table v (move owner r T H x)
    (act_nonzero _ (ht x))
  refine ⟨H,S,d,p,c,hd,hs,hp,hc,funext he,funext hT,?_⟩
  unfold cost
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun e _ => ?_)
  · unfold move H
    rw [vertex_iso v (fun i : Ends owner x => W i.val) (T x) (ht x)]
    exact congrArg (vertex v) (act_one (T x)).symm
  · rw [logCost,logCost]
    unfold H
    rw [power_iso]
    simp [pair]

end
end SmithGauge
