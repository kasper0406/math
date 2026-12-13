import SmithGaugeExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Every competitor over an algebraic extension of the ground field is
defined over a finite intermediate extension. This gives an equality of
attainable cost sets without an attainment assumption. -/
namespace SmithGauge
open Matrix
open scoped NNReal
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An invertible matrix whose entries lie in an intermediate field
already has its inverse over that field. -/
theorem lift_gauge {n : ℕ} (F : IntermediateField K L) (G : Gauge L n)
    (h : ∀ i j, G.val i j ∈ F) :
    ∃ B : Gauge F n, mapGauge (algebraMap F L) B = G := by
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => ⟨G.val i j,h i j⟩
  have he : (algebraMap F L).mapMatrix A = G.val := rfl
  have hd : A.det ≠ 0 := by
    intro hz
    have hu := (algebraMap F L).map_det A
    rw [hz,map_zero,he] at hu
    exact det_ne_zero_of_left_inverse G.inv_val hu.symm
  have hi := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)
  refine ⟨hi.unit,Units.ext ?_⟩
  change (algebraMap F L).mapMatrix hi.unit.val = _
  rw [hi.unit_spec]
  exact he

variable {E V : Type*} [Fintype E] {r : E → ℕ}

abbrev Coords (r : E → ℕ) := Σ h : Half E, Fin (r h.1) × Fin (r h.1)

def entries (G : Moves L r) (s : Coords r) : L := (G s.1).val s.2.1 s.2.2

/-- Adjoin all forward entries at once. There is a single field for
all ends of all edges, even across a finite list of competitors. -/
theorem finite_family (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {J : Type*} [Finite J] (G : J → Moves L r) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ B : J → Moves F r, ∀ j, mapMoves (algebraMap F L) r (B j) = G j := by
  let f : J × Coords r → L := fun x => entries (G x.1) x.2
  let S := Set.range f
  let F := IntermediateField.adjoin K S
  have hf : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hm (j : J) (h : Half E) (i k : Fin (r h.1)) : (G j h).val i k ∈ F :=
    IntermediateField.subset_adjoin K S (show (G j h).val i k ∈ S from
      ⟨(j,⟨h,i,k⟩),rfl⟩)
  choose B hB using fun j h => lift_gauge F (G j h) (hm j h)
  exact ⟨F,hf,B,fun j => funext (hB j)⟩

abbrev FiniteStage (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  {F : IntermediateField K L // FiniteDimensional K F}

theorem finite_moves (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Moves L r) :
    ∃ F : FiniteStage K L, ∃ B : Moves F.val r, mapMoves (algebraMap F.val L) r B = G := by
  obtain ⟨F,hF,B,hB⟩ := finite_family K (fun _ : Unit => G)
  exact ⟨⟨F,hF⟩,B (),hB ()⟩

variable [Fintype V] [DecidableEq V] [DecidableEq E] (w : Valuation L ℝ≥0)
    (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type*} (T : Tables K owner r Q) (M : Bonds K r)

/-- Cost of ground data after extension to the ambient valued field. -/
def enlarged := cost w owner r p
  (mapTables (algebraMap K L) owner r T) (mapBonds (algebraMap K L) r M)

/-- Restrict the given valuation to an intermediate field. -/
def stageCost (F : IntermediateField K L) :=
  cost (w.comap (algebraMap F L)) owner r p
    (mapTables (algebraMap K F) owner r T) (mapBonds (algebraMap K F) r M)

theorem stage_value (F : IntermediateField K L) (B : Moves F r) :
    enlarged w owner r p T M (mapMoves (algebraMap F L) r B) =
      stageCost w owner r p T M F B := by
  exact map_cost (w.comap (algebraMap F L)) w (algebraMap F L) (fun _ => rfl)
    owner r p (mapTables (algebraMap K F) owner r T) (mapBonds (algebraMap K F) r M) B

variable [Algebra.IsAlgebraic K L]

/-- Every realized value descends exactly, regardless of ties or rank. -/
theorem finite_value (G : Moves L r) :
    ∃ F : FiniteStage K L, ∃ B : Moves F.val r,
      stageCost w owner r p T M F.val B = enlarged w owner r p T M G := by
  obtain ⟨F,B,rfl⟩ := finite_moves K G
  exact ⟨F,B,(stage_value w owner r p T M F.val B).symm⟩

/-- Equality of attainable values over an algebraic extension and the
union of all finite intermediate stages, using one compatible valuation. -/
theorem finite_range :
    Set.range (enlarged w owner r p T M) =
      ⋃ F : FiniteStage K L, Set.range (stageCost w owner r p T M F.val) := by
  ext z
  constructor
  · rintro ⟨G,rfl⟩
    obtain ⟨F,B,hB⟩ := finite_value w owner r p T M G
    exact Set.mem_iUnion.mpr ⟨F,B,hB⟩
  · intro h
    obtain ⟨F,B,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨_,stage_value w owner r p T M F.val B⟩

/-- Equality of infima of attainable sets. A real lower bound is only
needed to separate the infimum into iterated real infima below. -/
theorem finite_sInf :
    sInf (Set.range (enlarged w owner r p T M)) =
      sInf (⋃ F : FiniteStage K L, Set.range (stageCost w owner r p T M F.val)) := by
  rw [finite_range]

/-- A lower bound witnessed on the ambient cost set suffices to take
the infimum of all finite-stage infima. No finite stage need minimize. -/
theorem finite_iInf (hb : BddBelow (Set.range (enlarged w owner r p T M))) :
    sInf (Set.range (enlarged w owner r p T M)) =
      ⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner r p T M F.val)) := by
  obtain ⟨F₀,_⟩ := finite_moves K (1 : Moves L r)
  let : Nonempty (FiniteStage K L) := ⟨F₀⟩
  let f := fun F : FiniteStage K L => sInf (Set.range (stageCost w owner r p T M F.val))
  have hs (F : FiniteStage K L) :
      Set.range (stageCost w owner r p T M F.val) ⊆ Set.range (enlarged w owner r p T M) := by
    rintro z ⟨B,rfl⟩
    exact ⟨_,stage_value w owner r p T M F.val B⟩
  have he (F : FiniteStage K L) : sInf (Set.range (enlarged w owner r p T M)) ≤ f F :=
    csInf_le_csInf hb (Set.range_nonempty _) (hs F)
  have hf : BddBelow (Set.range f) := ⟨_,Set.forall_mem_range.mpr he⟩
  refine le_antisymm (le_ciInf he) (le_csInf (Set.range_nonempty _) ?_)
  rintro z ⟨G,rfl⟩
  obtain ⟨F,B,hB⟩ := finite_value w owner r p T M G
  exact (ciInf_le hf F).trans (csInf_le (hb.mono (hs F)) ⟨B,hB⟩)

/-- Every tolerance above the infimum is witnessed by an actual gauge
over one finite extension. The witnessing extension may vary with ε. -/
theorem exists_finite_approx (hb : BddBelow (Set.range (enlarged w owner r p T M)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : FiniteStage K L, ∃ B : Moves F.val r,
      sInf (Set.range (enlarged w owner r p T M)) ≤ stageCost w owner r p T M F.val B ∧
      stageCost w owner r p T M F.val B < sInf (Set.range (enlarged w owner r p T M)) + ε := by
  obtain ⟨x,⟨G,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (enlarged w owner r p T M))
    (lt_add_of_pos_right _ hε)
  obtain ⟨F,B,hB⟩ := finite_value w owner r p T M G
  exact ⟨F,B,hB.symm ▸ csInf_le hb ⟨G,rfl⟩,hB.trans_lt hu⟩

omit [Fintype V] in
/-- Each ambient one-vertex competitor is an actual finite-stage competitor.
The opposite endpoints are held fixed in both fields. -/
theorem finite_star (x : V) :
    (∀ G, star w owner r p (mapTables (algebraMap K L) owner r T)
      (mapBonds (algebraMap K L) r M) 1 x ≤
      star w owner r p (mapTables (algebraMap K L) owner r T)
        (mapBonds (algebraMap K L) r M) G x) ↔
    (∀ (F : FiniteStage K L) (B : Moves F.val r),
      star (w.comap (algebraMap F.val L)) owner r p
        (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) 1 x ≤
      star (w.comap (algebraMap F.val L)) owner r p
        (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) B x) := by
  let f := fun G => star w owner r p (mapTables (algebraMap K L) owner r T)
    (mapBonds (algebraMap K L) r M) G x
  let g := fun (F : FiniteStage K L) (B : Moves F.val r) =>
    star (w.comap (algebraMap F.val L)) owner r p
      (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) B x
  have he (F : FiniteStage K L) (B : Moves F.val r) :
      f (mapMoves (algebraMap F.val L) r B) = g F B :=
    map_star (w.comap (algebraMap F.val L)) w (algebraMap F.val L) (fun _ => rfl)
      owner r p (mapTables (algebraMap K F.val) owner r T)
      (mapBonds (algebraMap K F.val) r M) B x
  have h1 (F : FiniteStage K L) : f 1 = g F 1 := by
    rw [← he]
    exact congrArg f (funext fun _ => (map_one _).symm)
  change (∀ G, f 1 ≤ f G) ↔ ∀ F B, g F 1 ≤ g F B
  constructor
  · intro h F B
    rw [← h1,← he]
    exact h _
  · intro h G
    obtain ⟨F,B,rfl⟩ := finite_moves K G
    rw [h1 F, he]
    exact h F B

theorem finite_minimum :
    (∀ G, enlarged w owner r p T M 1 ≤ enlarged w owner r p T M G) ↔
    (∀ (F : FiniteStage K L) (B : Moves F.val r),
      stageCost w owner r p T M F.val 1 ≤ stageCost w owner r p T M F.val B) := by
  have he (F : FiniteStage K L) :
      enlarged w owner r p T M 1 = stageCost w owner r p T M F.val 1 := by
    rw [← stage_value]
    exact congrArg _ (funext fun _ => (map_one _).symm)
  constructor
  · intro h F B
    rw [← he F,← stage_value]
    exact h _
  · intro h G
    obtain ⟨F,B,rfl⟩ := finite_moves K G
    rw [he F, stage_value]
    exact h F B

/-- Testing all one-vertex changes over finite intermediate fields is
equivalent to testing all simultaneous changes over those fields. Only
the ambient valuation must have divisible log lengths. -/
theorem finite_local_iff [∀ x, Fintype (Q x)] (hw : DivisibleLengths w)
    (hT : ∀ x, ∃ i, T x i ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
    (hn : ∀ e, 0 < r e) (hp : ∀ e, 0 < p e)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) :
    (∀ (F : FiniteStage K L) (B : Moves F.val r),
      stageCost w owner r p T M F.val 1 ≤ stageCost w owner r p T M F.val B) ↔
    (∀ x (F : FiniteStage K L) (B : Moves F.val r),
      star (w.comap (algebraMap F.val L)) owner r p
        (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) 1 x ≤
      star (w.comap (algebraMap F.val L)) owner r p
        (mapTables (algebraMap K F.val) owner r T) (mapBonds (algebraMap K F.val) r M) B x) := by
  have ht (x : V) : ∃ i, mapTables (algebraMap K L) owner r T x i ≠ 0 := by
    obtain ⟨i,hi⟩ := hT x
    exact ⟨i,(map_ne_zero_iff _ (algebraMap K L).injective).mpr hi⟩
  have hm (e : E) : (mapBonds (algebraMap K L) r M e).det ≠ 0 := by
    change ((algebraMap K L).mapMatrix (M e)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hM e)
  rw [← finite_minimum, enlarged, divisible_iff w owner r p _ _ ht hm hw hn hp hne]
  exact forall_congr' (finite_star w owner r p T M)

#print axioms lift_gauge
#print axioms finite_family
#print axioms stage_value
#print axioms finite_value
#print axioms finite_range
#print axioms finite_sInf
#print axioms finite_iInf
#print axioms exists_finite_approx
#print axioms finite_star
#print axioms finite_minimum
#print axioms finite_local_iff
end
end SmithGauge
