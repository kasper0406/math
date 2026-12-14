import SmithTreePrice

/-! Convexity in the pricing parameter uses simultaneous movement of
the gauges. The interpolation time is b*y/l, where l = a*x + b*y. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

variable {n : ℕ} {l x y w a b t : ℝ}

theorem scaled_max {I J : Type*} [Fintype I] [Fintype J] (m : I → J → ℝ≥0)
    (c : I → J → ℝ) (hm : ∃ i j, 0 < m i j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (he : l = a*x+b*y) (ht : l*t = b*y) :
    l*logMax m c t ≤ a*(x*logMax m c 0) + b*(y*logMax m c 1) := by
  let S := fun u : ℝ => {z | ∃ i j, 0 < m i j ∧ Real.log (m i j) + u * c i j = z}
  have bd (u) : BddAbove (S u) := by
    refine Set.Finite.bddAbove ((Set.finite_range
      (fun z : I × J => Real.log (m z.1 z.2) + u * c z.1 z.2)).subset ?_)
    rintro z ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  rw [← le_div_iff₀' hl]
  obtain ⟨i,j,h⟩ := hm
  refine csSup_le (s:= S t) ⟨_,i,j,h,rfl⟩ ?_
  rintro z ⟨u,v,huv,rfl⟩
  rw [le_div_iff₀' hl]
  have h1 (s : ℝ) : Real.log (m u v) + s*c u v ≤ logMax m c s :=
    le_csSup (bd s) ⟨u,v,huv,rfl⟩
  calc
    _ = a*(x*(Real.log (m u v) + 0*c u v)) + b*(y*(Real.log (m u v) + 1*c u v)) := by
      rw [mul_add,← mul_assoc l t,ht,he]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h1 0) hx.le) ha)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 1) hy.le) hb)

def fee (n : ℕ) (w : ℝ) (z : ℕ → ℝ) :=
  Real.log (∑ i ∈ range n, Real.exp ((1/w)*z i)) / (1/w)

/-- Weighted prefix domination implies a comparison of logarithmic power
sums. Only the list on the left has to be sorted. -/
theorem fee_compare (hn : 0 < n) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (L X Y : ℕ → ℝ) (ho : ∀ i, i+1 < n → L (i+1) ≤ L i)
    (hp : ∀ k ≤ n, ∑ i ∈ range k, L i ≤
      a*(∑ i ∈ range k, X i) + b*(∑ i ∈ range k, Y i)) :
    fee n w L ≤ a*fee n w X + b*fee n w Y := by
  have hw' : 0 < 1 / w := by positivity
  let f := weight n (1/w) L
  have hu := TreeSmith.weightedNonneg n f (fun i => a*(X i-L i) + b*(Y i-L i))
    (by simp [f,weight]) (weightOrder hn hw' L ho).1 (by
      intro j hj _
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib]
      nlinarith only [hp (j+1) hj,congrArg (fun z => z*(∑ i ∈ range (j+1), L i)) hab])
  have hs : 0 ≤ a*(fee n w X-fee n w L) + b*(fee n w Y-fee n w L) := by
    apply hu.trans
    have hh (i : ℕ) : f i * (a*(X i-L i) + b*(Y i-L i)) =
        a*(f i*(X i-L i)) + b*(f i*(Y i-L i)) := by ring
    simp only [hh,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (SmithTangent.supporting hn hw' L X) ha)
      (mul_le_mul_of_nonneg_left (SmithTangent.supporting hn hw' L Y) hb)
  nlinarith only [hs,congrArg (fun z => z * fee n w L) hab]

theorem fee_edge (D : ℕ → ℝ → ℝ) (s : ℝ) (hw : 0 < w) (hl : 0 < l) :
    fee n w (fun i => l*inc D i s) = l * edge n (l/w) D s := by
  unfold fee edge
  simp only [show ∀ z : ℝ, 1/w*(l*z) = l/w*z by intro; ring]
  field_simp

end
end SmithGauge
