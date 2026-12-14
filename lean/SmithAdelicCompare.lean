import SmithAdelicFee

/-! The finite-set comparison from the vertex slope and edge prefix
inequalities. The latter are hypotheses here. The proof uses the dual
cost directly, without gluing laws on a tree. -/
namespace SmithGauge.Adelic
open Finset SmithVariation
open scoped NNReal
noncomputable section

variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q)
    (w : E → ℝ) (F : (∀ x,Q x) → K)

variable (z : Scores r) (m : V → ℝ)

def reweight (t : ℝ) (z : Scores r) : Scores r := fun h j => t * z h j

omit [Fintype V] [DecidableEq E] [∀ x,Fintype (Q x)] in
theorem rescale_cover (hc : Covered owner r T z m) {t : ℝ} (ht : 0 ≤ t) :
    Covered owner r T (reweight r t z) (fun i => t*m i) := by
  intro i j hij
  simp only [reweight,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hc i j hij) ht

/-- A permutation records the ordering of the matched pairs. -/
def ListOf (e : E) (L : ℕ → ℝ) :=
  ∃ σ : Equiv.Perm (Fin (r e)), ∀ j : Fin (r e),
    L j.val = z (e,false) (σ j) + z (e,true) (σ j)

omit [Fintype E] [DecidableEq E] in
theorem read_list (e : E) (L : ℕ → ℝ) (ho : ListOf r z e L) (t : ℝ) :
    logBill (r e) (w e) t L =
      partitionFee (w e) (reweight r t z (e,false)) (reweight r t z (e,true)) := by
  obtain ⟨σ,hs⟩ := ho
  rw [logBill,partitionFee,Finset.sum_range]
  congr 2
  conv_rhs => rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun j _ => by rw [hs,mul_add]; rfl

def invoice (r : E → ℕ) (w : E → ℝ) (l : ℝ) (A : V → Ω → ℝ)
    (X : E → Ω → ℕ → ℝ) (v : Ω) :=
  l*(∑ i, A i v) + ∑ e, logBill (r e) (w e) l (X e v)

variable (l : ℝ) (A : V → Ω → ℝ) (X : E → Ω → ℕ → ℝ) (L : E → ℕ → ℝ)

omit [DecidableEq V] [DecidableEq E] in
theorem charge (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) (hr : ∀ e, 0 < r e)
    (hv : ∀ i, -m i ≤ ∑ v, μ v * A i v)
    (ho : ∀ e, ListOf r z e (L e)) (hp : ∀ e, Prefix (r e) μ (X e) (L e)) :
    let S := ∑ v, μ v
    S * dualCost r w (reweight r (l/S) z) (fun i => l/S * m i) ≤
      ∑ v, μ v * invoice r w l A X v := by
  intro S
  have hedge (e) : S*partitionFee (w e) (reweight r (l/S) z (e,false))
      (reweight r (l/S) z (e,true)) ≤ ∑ v, μ v * logBill (r e) (w e) l (X e v) := by
    rw [← read_list r w z e (L e) (ho e)]
    exact aggregate μ _ _ (hr e) (w e) l (hw e) hl hμ hs (hp e)
  have he := sum_le_sum (s:=univ) (fun e _ => hedge e)
  rw [← mul_sum,sum_comm] at he
  simp only [← mul_sum] at he
  have hA := sum_le_sum (s:=univ) (fun i _ => hv i)
  rw [sum_neg_distrib,sum_comm] at hA
  simp only [← mul_sum] at hA
  have hA' : -(S*∑ i, l/S*m i) ≤ ∑ v, μ v * (l*(∑ i, A i v)) := by
    rw [← mul_sum,← mul_assoc,mul_div_cancel₀ _ (show S ≠ 0 from hs.ne'),← mul_neg]
    apply (mul_le_mul_of_nonneg_left hA hl.le).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [dualCost,mul_sub,invoice,mul_add,sum_add_distrib]
  exact (sub_eq_neg_add _ _).le.trans (add_le_add hA' he)

omit [∀ x,Fintype (Q x)] in
theorem compare (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (he : evaluate owner r T 1 = F)
    (hc : Covered owner r T z m)
    (hv : ∀ i, -m i ≤ ∑ v, μ v * A i v)
    (ho : ∀ e, ListOf r z e (L e)) (hp : ∀ e, Prefix (r e) μ (X e) (L e))
    {H : ℝ} (hH : H ∈ lowerBounds (supportValues owner w F)) :
    0 ≤ ∑ v, μ v * (invoice r w l A X v - H) := by
  have hr := widths_pos owner r T 1 i (by rwa [he])
  have ht := rescale_cover owner r T z m hc (div_pos hl hs).le
  have hu := charge μ r w z m l A X L hμ hs hw hl hr hv ho hp
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (hH ⟨r,T,_,_,he,ht,rfl⟩) hs.le).trans hu

end
end SmithGauge.Adelic
