import SmithScale

/-! Convexity for the ordered log-minor paths of a single bond. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    {n : ℕ} {l x y w a b t : ℝ}

theorem scaled_prefix (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (u z : Fin n → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (he : l = a*x+b*y) (ht : l*t = b*y)
    (k : ℕ) (hk : k ≤ n) :
    l*path v M u z k t ≤ a*(x*path v M u z k 0) + b*(y*path v M u z k 1) := by
  obtain ⟨d,A,B,hd,hs,hA,hB,rfl⟩ := exists_sorted v M hm
  by_cases hz : k = 0
  · simp [path,hz]
  obtain ⟨i,j,hij⟩ := (SmithMax.exists_max_minor v k A d B hA hB (SmithPrefix.front hk)
    (SmithPrefix.best v d hd hs hk)).2
  have hu := SmithReduction.prodPos v d hd (SmithPrefix.front hk).val
  unfold path
  rw [ite_eq_right hz]
  exact scaled_max _ _ ⟨i,j,hij.symm ▸ hu⟩ ha hb hx hy hl he ht

theorem inc_start (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (i : ℕ) (hi : i+1 < n) :
    inc (path v M 0 0) (i+1) 0 ≤ inc (path v M 0 0) i 0 := by
  obtain ⟨d,A,B,hd,hs,hA,hB,rfl⟩ := exists_sorted v M hm
  have he := (valid v d hd hs A B hA hB 0 0).2.2
  unfold present at he
  rw [he _ hi,he i (by omega)]
  exact ordered v d hd hs i hi

theorem inc_time (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    {u z c d : Fin n → Kˣ} (hc : Times v u c t) (hd : Times v z d t)
    (i : ℕ) (hi : i+1 < n) :
    inc (path v M (dir v u) (dir v z)) (i+1) t ≤
      inc (path v M (dir v u) (dir v z)) i t := by
  have h (k : ℕ) : path v M (dir v u) (dir v z) k t =
      path v (pair M (scale c) (scale d)) 0 0 k 0 := by
    rw [path_time v M _ _ (dir v c) (dir v d) (time_dir v hc) (time_dir v hd),
      pair_scale]
    exact rescale v M _ _ (fun j => (c⁻¹ j).ne_zero) (fun j => (d⁻¹ j).ne_zero) k
  simp only [inc,h]
  exact inc_start v _ (pair_det hm _ _) i hi

theorem scaled_edge (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (hn : 0 < n) (hw : 0 < w) {u z c d : Fin n → Kˣ}
    (hc : Times v u c t) (hd : Times v z d t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hx : 0 < x) (hy : 0 < y) (hl : 0 < l)
    (he : l = a*x+b*y) (ht : l*t = b*y) :
    let D := path v M (dir v u) (dir v z)
    l*edge n (l/w) D t ≤ a*(x*edge n (x/w) D 0) + b*(y*edge n (y/w) D 1) := by
  intro D
  rw [← fee_edge D t hw hl,← fee_edge D 0 hw hx,← fee_edge D 1 hw hy]
  refine fee_compare hn hw ha hb hab _ _ _ (fun i hi =>
    mul_le_mul_of_nonneg_left (inc_time v M hm hc hd i hi) hl.le) ?_
  intro k hk
  have h (s : ℝ) : ∑ i ∈ range k, inc D i s = D k s := by
    rw [show (∑ i ∈ range k, inc D i s) = D k s - D 0 s from
      sum_range_sub (fun j => D j s) k]
    simp [D,path]
  simp only [← mul_sum,h]
  exact scaled_prefix v M hm _ _ ha hb hx hy hl he ht k hk

end
end SmithGauge
