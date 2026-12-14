import GrowthSeedWidths

/-! Spectral covers on every triple of rows, and simultaneously on
all rows when the three tests depend only on the incident row. -/
namespace GrowthSeed
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H A I J K : Type} [RCLike 𝕜] [Fintype H] [DecidableEq H] [Fintype A]
  {c : A → 𝕜} {X Y Z : A → Matrix H H 𝕜}

def scaled (x : A → I → ℝ) (u : A → ℝ) (s : A) (i : I) := x s i / u s

theorem Cover.scale {d : A → ℝ} {x : A → I → ℝ} {y : A → J → ℝ} {z : A → K → ℝ}
    (h : Cover d x y z) (u v w : A → ℝ) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ s, 0 ≤ w s) (hx : ∀ s, u s = 0 → ∀ i, x s i = 0)
    (hy : ∀ s, v s = 0 → ∀ j, y s j = 0) (hz : ∀ s, w s = 0 → ∀ k, z s k = 0) :
    Cover (fun s => d s * (u s * (v s * w s))) (scaled x u) (scaled y v) (scaled z w) := by
  refine ⟨fun s => mul_nonneg (h.hc _) (mul_nonneg (hu _) (mul_nonneg (hv _) (hw _))),
    fun s i => div_nonneg (h.hx _ _) (hu _),fun s j => div_nonneg (h.hy _ _) (hv _),
    fun s k => div_nonneg (h.hz _ _) (hw _),?_⟩
  intro i j k
  apply (h.covers i j k).trans_eq
  refine sum_congr rfl fun s _ => ?_
  unfold scaled
  by_cases a : u s = 0
  · simp [hx s a,a]
  by_cases b : v s = 0
  · simp [hy s b,b]
  by_cases f : w s = 0
  · simp [hz s f,f]
  field_simp

theorem Exact.fixed (he : Exact c X Y Z) (i j k : H)
    {U : Matrix H I 𝕜} {V : Matrix H J 𝕜} {W : Matrix H K 𝕜}
    (hu : Flat U) (hv : Flat V) (hw : Flat W) :
    Cover (fun s => ‖c s‖) (row X U i) (row Y V j) (row Z W k) :=
  ⟨fun _ => norm_nonneg _,fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,
    fun _ _ => norm_nonneg _,he.major i j k hu hv hw⟩

/-- General row tests. Zero target coordinates may be removed by
restricting the three column types before applying this statement. -/
theorem Exact.any (he : Exact c X Y Z) (i j k : H)
    {U : Matrix H I 𝕜} {V : Matrix H J 𝕜} {W : Matrix H K 𝕜}
    (hu : ∀ x, U j x ≠ 0) (hv : ∀ y, V k y ≠ 0) (hw : ∀ z, W i z ≠ 0) :
    Cover (fun s => ‖c s‖) (fun s x => row X U i s x / ‖U j x‖)
      (fun s y => row Y V j s y / ‖V k y‖) (fun s z => row Z W k s z / ‖W i z‖) := by
  refine ⟨fun _ => norm_nonneg _,fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _),
    fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _),
    fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩
  intro x y z
  have ht := norm_sum_le univ (fun s =>
    c s * (spec U (X s) i x * (spec V (Y s) j y * spec W (Z s) k z)))
  rw [he.test] at ht
  simp only [norm_mul] at ht
  simp only [row,div_mul_div_comm]
  simp only [← mul_div_assoc,← sum_div]
  exact (one_le_div (mul_pos (norm_pos_iff.mpr (hu x))
    (mul_pos (norm_pos_iff.mpr (hv y)) (norm_pos_iff.mpr (hw z))))).mpr ht

def array (X : A → Matrix H H 𝕜) (U : H → Matrix H I 𝕜) (s : A) (p : H × I) :=
  row X (U p.1) p.1 s p.2

theorem Exact.all (he : Exact c X Y Z)
    {U : H → Matrix H I 𝕜} {V : H → Matrix H J 𝕜} {W : H → Matrix H K 𝕜}
    (hu : ∀ i, Flat (U i)) (hv : ∀ j, Flat (V j)) (hw : ∀ k, Flat (W k)) :
    Cover (fun s => ‖c s‖) (array X U) (array Y V) (array Z W) :=
  ⟨fun _ => norm_nonneg _,fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,
    fun _ _ => norm_nonneg _,fun x y z =>
      he.major x.1 y.1 z.1 (hu _) (hv _) (hw _) x.2 y.2 z.2⟩

def unit (X : A → Matrix H H 𝕜) (U : H → Matrix H I 𝕜) (d : ℝ) :=
  scaled (array X U) (fun s => d * ‖X s‖)

def cost (X Y Z : A → Matrix H H 𝕜) (s : A) := ‖X s‖ * ‖Y s‖ * ‖Z s‖

theorem Exact.normalized (he : Exact c X Y Z)
    {U : H → Matrix H I 𝕜} {V : H → Matrix H J 𝕜} {W : H → Matrix H K 𝕜}
    (hu : ∀ i, Flat (U i)) (hv : ∀ j, Flat (V j)) (hw : ∀ k, Flat (W k))
    (d : ℝ) (hd : 0 < d) :
    Cover (fun s => d^3 * (‖c s‖ * cost X Y Z s))
      (unit X U d) (unit Y V d) (unit Z W d) := by
  have hh {T : Type} (B : A → Matrix H H 𝕜) (M : H → Matrix H T 𝕜)
      (s : A) (h : d*‖B s‖ = 0) (i) : array B M s i = 0 := by
    have hz : B s = 0 := norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne')
    simp [array,row,spec,hz]
  have hw' : (fun s => d^3 * (‖c s‖ * cost X Y Z s)) =
      (fun s => ‖c s‖ * (d*‖X s‖ * (d*‖Y s‖ * (d*‖Z s‖)))) := by
    funext s
    unfold cost
    ring
  rw [hw']
  exact (he.all hu hv hw).scale _ _ _ (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => by positivity) (hh X U) (hh Y V) (hh Z W)

#print axioms Exact.fixed
#print axioms Exact.normalized
end
end GrowthSeed
