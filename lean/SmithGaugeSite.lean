import SmithGauge

/-! The induced action on a finite coefficient table. The physical
index is passive. The number of active legs can be zero. -/
namespace SmithGauge
open Finset SmithChart SmithVariation
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    {L P : Type*} [Fintype L] [DecidableEq L] {r : L → ℕ}

abbrev Slot (P : Type*) (r : L → ℕ) := P × (∀ i, Fin (r i))

def act (G : ∀ i, Gauge K (r i)) (T : Slot P r → K) (x : Slot P r) :=
  ∑ y : ∀ i, Fin (r i), (∏ i, (G i).val (x.2 i) (y i)) * T (x.1,y)

theorem act_mul (G H : ∀ i, Gauge K (r i)) (T : Slot P r → K) :
    act (fun i => G i * H i) T = act G (act H T) := by
  ext x
  simp only [act,Units.val_mul,Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul]
  rw [sum_comm]
  simp only [prod_mul_distrib,mul_assoc,Finset.mul_sum]

theorem act_scale (a : ∀ i, Fin (r i) → Kˣ) (T : Slot P r → K) (x : Slot P r) :
    act (fun i => scale (a i)) T x = (∏ i, coeff (a i) (x.2 i)) * T x := by
  unfold act
  rw [sum_eq_single x.2]
  · simp [scale,coeff]
  · intro y _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ i) (by
      change Matrix.diagonal _ (x.2 i) (y i) = _
      exact Matrix.diagonal_apply_ne _ (Ne.symm hi)),zero_mul]
  · simp

theorem act_one (T : Slot P r → K) : act (fun _ => 1) T = T := by
  have h (m : ℕ) : scale (fun _ : Fin m => (1:Kˣ)) = 1 :=
    Units.ext (by exact Matrix.diagonal_one)
  have he := act_scale (r := r) (fun _ _ => (1:Kˣ)) T
  simp only [h, coeff, Units.val_one, Finset.prod_const_one, one_mul] at he
  exact funext he

theorem act_cancel (G : ∀ i, Gauge K (r i)) (T : Slot P r → K) :
    act (fun i => (G i)⁻¹) (act G T) = T := by
  rw [← act_mul]
  simp only [inv_mul_cancel,act_one]

theorem act_nonzero (G : ∀ i, Gauge K (r i)) {T : Slot P r → K}
    (h : ∃ x, T x ≠ 0) : ∃ x, act G T x ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  by_contra! hz
  apply hx
  rw [← act_cancel G T,show act G T = 0 from funext hz]
  simp [act]

theorem act_bound (U : ∀ i, Gauge v.valuationSubring (r i))
    (T : Slot P r → K) {D : ℝ≥0} (h : ∀ x, v (T x) ≤ D) (x : Slot P r) :
    v (act (fun i => iso v (U i)) T x) ≤ D := by
  apply v.map_sum_le
  intro y _
  rw [map_mul,map_prod]
  have hu : ∀ i, v ((iso v (U i)).val (x.2 i) (y i)) ≤ 1 :=
    fun i => ((U i).val (x.2 i) (y i)).property
  exact (mul_le_of_le_one_left zero_le
    (Finset.prod_le_one (fun i _ => hu i))).trans (h _)

def vertex (T : Slot P r → K) := site v T 0 0

def motion (a : ∀ i, Fin (r i) → Kˣ) (x : Slot P r) : ℝ :=
  ∑ i, Real.log (v (coeff (a i) (x.2 i)))

variable [Fintype P]
omit [DecidableEq L] in
theorem vertex_of_max (T : Slot P r → K) (x : Slot P r)
    (hx : 0 < v (T x)) (h : ∀ y, v (T y) ≤ v (T x)) :
    vertex v T = Real.log (v (T x)) := by
  classical
  exact (existsSlope (fun i (_ : Unit) => v (T i)) (fun _ _ => 0) hx
    (fun i _ => h i) ⟨x,(),rfl⟩).1

theorem vertex_le (U : ∀ i, Gauge v.valuationSubring (r i)) (T : Slot P r → K)
    (ht : ∃ x, T x ≠ 0) : vertex v (act (fun i => iso v (U i)) T) ≤ vertex v T := by
  let G := fun i => iso v (U i)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := act_nonzero G ⟨x,hx⟩
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => v (T i)) ⟨x,mem_univ _⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => v (act G T i)) ⟨y,mem_univ _⟩
  have hp := (v.pos_iff.mpr hx).trans_le (ha x (mem_univ _))
  have hq := (v.pos_iff.mpr hy).trans_le (hb y (mem_univ _))
  rw [vertex_of_max v _ b hq (fun i => hb i (mem_univ _)),
    vertex_of_max v _ a hp (fun i => ha i (mem_univ _))]
  exact Real.log_le_log (NNReal.coe_pos.mpr hq)
    (NNReal.coe_le_coe.mpr (act_bound v U T (fun i => ha i (mem_univ _)) b))

theorem vertex_iso (U : ∀ i, Gauge v.valuationSubring (r i)) (T : Slot P r → K)
    (ht : ∃ x, T x ≠ 0) : vertex v (act (fun i => iso v (U i)) T) = vertex v T := by
  apply le_antisymm (vertex_le v U T ht)
  have he := vertex_le v (fun i => (U i)⁻¹) _ (act_nonzero (fun i => iso v (U i)) ht)
  simpa only [map_inv,act_cancel] using he

omit [Fintype P] in
theorem vertex_scale (a : ∀ i, Fin (r i) → Kˣ) (T : Slot P r → K) :
    vertex v (act (fun i => scale (a i)) T) = site v T (motion v a) 1 := by
  unfold vertex site logMax
  apply congrArg sSup
  ext z
  simp only [Set.mem_ofPred_eq,act_scale,zero_mul,one_mul,add_zero]
  apply exists_congr
  intro x
  apply exists_congr
  intro u
  have hp (i : L) : 0 < (v (coeff (a i) (x.2 i)) : ℝ) :=
    NNReal.coe_pos.mpr (v.pos_iff.mpr (a i (x.2 i)).ne_zero)
  rw [map_mul,map_prod]
  have hv := prod_pos (s := univ) (fun i _ => NNReal.coe_pos.mp (hp i))
  rw [mul_pos_iff_of_pos_left hv]
  refine and_congr_right fun h => ?_
  rw [NNReal.coe_mul,Real.log_mul (NNReal.coe_pos.mpr hv).ne' (NNReal.coe_pos.mpr h).ne',
    NNReal.coe_prod, Real.log_prod (fun i _ => (hp i).ne'),add_comm]
  rfl

theorem vertex_start (U : ∀ i, Gauge v.valuationSubring (r i)) (T : Slot P r → K)
    (ht : ∃ x, T x ≠ 0) (a : ∀ i, Fin (r i) → Kˣ) :
    site v (act (fun i => iso v (U i)) T) (motion v a) 0 = vertex v T := by
  rw [← vertex_iso v U T ht]
  simp only [vertex, site, logMax, zero_mul]

theorem vertex_finish (U V : ∀ i, Gauge v.valuationSubring (r i)) (T : Slot P r → K)
    (ht : ∃ x, T x ≠ 0) (a : ∀ i, Fin (r i) → Kˣ) :
    site v (act (fun i => iso v (U i)) T) (motion v a) 1 =
      vertex v (act (fun i => iso v (V i) * scale (a i) * iso v (U i)) T) := by
  rw [act_mul, act_mul, vertex_iso v V _ (act_nonzero _ (act_nonzero _ ht)), vertex_scale]

#print axioms act_mul
#print axioms act_cancel
#print axioms vertex_iso
#print axioms vertex_start
#print axioms vertex_finish
end
end SmithGauge
