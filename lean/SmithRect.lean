import SmithIdeal
import SmithGaugeExtension

/-! The two-site Smith measurement over arbitrary nonarchimedean fields.
All costs here are power sums, before applying the logarithm and scaling.
A bond of the flattening rank already attains the infimum. -/
namespace SmithIdeal
open Matrix SmithReductionSpectrum Finset
open scoped NNReal Kronecker
noncomputable section

variable {K I J R S : Type*} [Field K] (v : Valuation K ℝ≥0)
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

def costs (p : ℝ) (T : Matrix I J K) : Set ℝ :=
  {c | ∃ (n : ℕ) (U : Matrix I (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (V : Matrix (Fin n) J K),
    U * M * V = T ∧ c = ((peak v U * peak v V : ℝ≥0) : ℝ)^p * power v p M}

/-- The minimum ranges over all inner dimensions, all entries of the
two outer matrices, and all square bonds, including singular ones. -/
theorem least (p : ℝ) (hp : 0 < p) (T : Matrix I J K) :
    IsLeast (costs v p T) (rect v p T) := by
  classical
  have lower : rect v p T ∈ lowerBounds (costs v p T) := by
    rintro _ ⟨n,U,M,V,rfl,rfl⟩
    exact rect_le v p hp M U V (le_peak v _) (le_peak v _)
  obtain ⟨d,U,V,_,hu,hv,he,hp'⟩ := minimal v T
  refine ⟨⟨T.rank,U,diagonal d,V,he.symm,le_antisymm
    (lower ⟨T.rank,U,diagonal d,V,he.symm,rfl⟩) ?_⟩,lower⟩
  have h : ((peak v U * peak v V : ℝ≥0) : ℝ) ≤ 1 :=
    NNReal.coe_le_coe.mpr (mul_le_one' (peak_le v _ hu) (peak_le v _ hv))
  rw [hp' p hp]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (Real.rpow_le_one (NNReal.coe_nonneg _) h hp.le)

theorem map_rect {L : Type*} [Field L] (w : Valuation L ℝ≥0) (φ : K →+* L)
    (hφ : ∀ x, w (φ x) = v x) (p : ℝ) (T : Matrix I J K) :
    rect w p (T.map φ) = rect v p T := by
  have h : (pad T).map φ = pad (T.map φ) := by
    ext i j
    cases i <;> cases j <;> simp [pad]
  rw [rect,rect,← h,SmithGauge.map_power v w φ hφ]

theorem least_extension {L : Type*} [Field L] (w : Valuation L ℝ≥0) (φ : K →+* L)
    (hφ : ∀ x, w (φ x) = v x) (p : ℝ) (hp : 0 < p) (T : Matrix I J K) :
    IsLeast (costs w p (T.map φ)) (rect v p T) := by
  rw [← map_rect v w φ hφ p T]
  exact least w p hp _

theorem contract (p : ℝ) (hp : 0 < p) (T : Matrix I J K)
    (U : Matrix R I K) (V : Matrix J S K)
    (hu : ∀ i j, v (U i j) ≤ 1) (hv : ∀ i j, v (V i j) ≤ 1) :
    rect v p (U*T*V) ≤ rect v p T := by
  obtain ⟨d,A,B,_,ha,hb,he,hp'⟩ := minimal v T
  have hx : ∀ i j, v ((U*A) i j) ≤ 1 := by simpa using bound_mul v U A hu ha
  have hy : ∀ i j, v ((B*V) i j) ≤ 1 := by simpa using bound_mul v B V hb hv
  have hf : U*T*V = (U*A) * diagonal d * (B*V) := by
    conv_lhs => rw [he]
    simp only [Matrix.mul_assoc]
  rw [hf,hp' p hp]
  simpa using rect_le v p hp (diagonal d) _ _ hx hy

theorem rect_square (p : ℝ) (hp : 0 < p) (T : Matrix I I K) :
    rect v p T = power v p T := by
  have hi : ∀ i j, v ((1 : Matrix I I K) i j) ≤ 1 := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  apply le_antisymm
  · simpa using rect_le v p hp T _ _ hi hi
  obtain ⟨d,U,V,_,hu,hv,he,hp'⟩ := minimal v T
  rw [hp' p hp]
  conv_lhs => rw [he]
  simpa using power_le v p hp (diagonal d) _ _ hu hv

/-- Two matrices related by integral maps on the two sides. -/
def Factors (X : Matrix I J K) (Y : Matrix R S K) : Prop :=
  ∃ (A : Matrix I R K) (B : Matrix S J K),
    (∀ i j, v (A i j) ≤ 1) ∧ (∀ i j, v (B i j) ≤ 1) ∧ X = A*Y*B

theorem Factors.le {X : Matrix I J K} {Y : Matrix R S K}
    (h : Factors v X Y) (p : ℝ) (hp : 0 < p) : rect v p X ≤ rect v p Y := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  exact contract v p hp Y A B ha hb

def rowIn (I J K : Type*) [Field K] [DecidableEq I] : Matrix (I ⊕ J) I K :=
  Matrix.of fun i j => Sum.elim (fun k => (1 : Matrix I I K) k j) (fun _ => 0) i

def colIn (I J K : Type*) [Field K] [DecidableEq J] : Matrix J (I ⊕ J) K :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) ((1 : Matrix J J K) i) j

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem rowIn_le (i : I ⊕ J) (j : I) : v (rowIn I J K i j) ≤ 1 := by
  cases i <;> simp [rowIn,Matrix.one_apply,apply_ite]
  split <;> simp

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem colIn_le (i : J) (j : I ⊕ J) : v (colIn I J K i j) ≤ 1 := by
  cases j <;> simp [colIn,Matrix.one_apply,apply_ite]
  split <;> simp

theorem padded (X : Matrix I J K) : Factors v (pad X) X ∧ Factors v X (pad X) := by
  constructor
  · refine ⟨rowIn I J K,colIn I J K,rowIn_le v,colIn_le v,?_⟩
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,pad,rowIn,colIn,Matrix.one_apply]
  · refine ⟨(rowIn I J K)ᵀ,(colIn I J K)ᵀ,fun i j => rowIn_le v j i,fun i j => colIn_le v j i,?_⟩
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,pad,rowIn,colIn,Matrix.one_apply]

variable {I' J' R' S' : Type*} [Fintype I'] [Fintype J'] [Fintype R'] [Fintype S']
    {X : Matrix I J K} {Y : Matrix R S K} {X' : Matrix I' J' K} {Y' : Matrix R' S' K}

omit [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] in
theorem Factors.product (h : Factors v X Y) (g : Factors v X' Y') :
    Factors v (X ⊗ₖ X') (Y ⊗ₖ Y') := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  obtain ⟨C,D,hc,hd,rfl⟩ := g
  refine ⟨A ⊗ₖ C,B ⊗ₖ D,?_,?_,?_⟩
  · intro i j
    rw [kroneckerMap_apply,map_mul]
    exact mul_le_one' (ha _ _) (hc _ _)
  · intro i j
    rw [kroneckerMap_apply,map_mul]
    exact mul_le_one' (hb _ _) (hd _ _)
  · rw [mul_kronecker_mul,mul_kronecker_mul]

omit [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] in
theorem Factors.sum (h : Factors v X Y) (g : Factors v X' Y') :
    Factors v (fromBlocks X 0 0 X') (fromBlocks Y 0 0 Y') := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  obtain ⟨C,D,hc,hd,rfl⟩ := g
  refine ⟨fromBlocks A 0 0 C,fromBlocks B 0 0 D,?_,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [ha,hc]
  · rintro (i|i) (j|j) <;> simp [hb,hd]
  · simp [fromBlocks_multiply]

theorem rect_product (p : ℝ) (hp : 0 < p) (T : Matrix I J K) (U : Matrix R S K) :
    rect v p (T ⊗ₖ U) = rect v p T * rect v p U := by
  have he : rect v p (T ⊗ₖ U) = rect v p (pad T ⊗ₖ pad U) :=
    le_antisymm (Factors.le v (Factors.product v (padded v T).2 (padded v U).2) p hp)
      (Factors.le v (Factors.product v (padded v T).1 (padded v U).1) p hp)
  rw [he,rect_square v p hp,power_kronecker]
  rfl

theorem rect_sum (p : ℝ) (hp : 0 < p) (T : Matrix I J K) (U : Matrix R S K) :
    rect v p (fromBlocks T 0 0 U) = rect v p T + rect v p U := by
  have he : rect v p (fromBlocks T 0 0 U) = rect v p (fromBlocks (pad T) 0 0 (pad U)) :=
    le_antisymm (Factors.le v (Factors.sum v (padded v T).2 (padded v U).2) p hp)
      (Factors.le v (Factors.sum v (padded v T).1 (padded v U).1) p hp)
  rw [he,rect_square v p hp,power_directSum]
  rfl

#print axioms least
#print axioms least_extension
#print axioms contract
#print axioms rect_square
#print axioms rect_product
#print axioms rect_sum
end
end SmithIdeal
