import SmithLiftLeading
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A sufficient support criterion in arbitrary characteristic,
allowing ties and arbitrary coefficients below each leading position. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K K' L E I : Type} [Field K] [Field K'] [Fintype L] [DecidableEq L]
    [Fintype E] [Fintype I] {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {g : ∀ l, A l → ℝ}
    {p : ∀ l, Law (A l)} {q : Law E}

theorem leading_lift (hr : Rational p) (h : ∀ l, q.map (t.ix l) = p l)
    (hx : ∀ e, 0 < q.w e → Leading t c g e) : Lift t c p := by
  obtain ⟨n,hn,x,hq,hw⟩ := sample hr h
  let d := fun l i => (places (rowWord t x l) i).card
  choose f hf ho using fun l => refine_order (fun i => -(d l i : ℝ))
  have hl (l : L) (i j : A l) (hij : f l i < f l j) : d l j ≤ d l i := by
    by_contra! hlt
    exact hij.not_ge (ho l j i (neg_lt_neg (by exact_mod_cast hlt))).le
  obtain ⟨w,he⟩ := detect_word x (fun k => hx _ (hq k))
  have hh : JointRelations f d (standardProduct K (rowWord t x)) :=
    loose_product _ (fun _ _ => rfl) hl
  exact lift_of_one hn hf hw (probe_relations hh w) he

omit [DecidableEq L] [Fintype E] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)] in
theorem Leading.map (φ : K →+* K') {x : E} (h : Leading t c g x) :
    Leading t (fun i e => φ (c i e)) g x := by
  obtain ⟨w,he,hx⟩ := h
  have hh (e : E) : lin (fun i e => φ (c i e)) (fun i => φ (w i)) e ≠ 0 ↔
      lin c w e ≠ 0 := by
    simp only [lin,← map_mul,← map_sum,map_ne_zero_iff _ φ.injective]
  exact ⟨_,(hh x).mpr he,fun y hy => hx y ((hh y).mp hy)⟩

theorem leading_rows (hr : Rational p) (h : ∀ l, q.map (t.ix l) = p l)
    (hx : ∀ e, 0 < q.w e → Leading t c g e) : SparseRows t c p := by
  let φ := algebraMap K (AlgebraicClosure K)
  exact (sparseRows_map_iff φ).mp (leading_lift hr h (fun e he => (hx e he).map φ)).rows

theorem leading_geometric [Nonempty L] (φ : K →+* K')
    (hr : Rational p) (hp : ∀ l i, 0 < (p l).w i) (h : ∀ l, q.map (t.ix l) = p l)
    (hx : ∀ e, 0 < q.w e → Leading t c g e) : Balanced t (fun i e => φ (c i e)) p :=
  (leading_rows hr h hx).geometric φ hr hp

#print axioms leading_lift
#print axioms leading_rows
#print axioms leading_geometric
end
end SmithMixed.Flag.Joint.Highest
