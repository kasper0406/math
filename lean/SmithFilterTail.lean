import SmithFilterRank
import Mathlib.LinearAlgebra.Matrix.Block

/-! A nonuniform matching criterion. One needs nonvanishing minors
only on the upper sets of the probability flag. -/
namespace SmithMixed.Rank
open Price Finset Matrix
noncomputable section

variable {K W : Type} [Field K] [Fintype W] [DecidableEq W] (q : Law W)
    (T : Matrix W W K)

def upper (b : ℝ) (i : W) := b ≤ q.w i
instance (b : ℝ) : DecidablePred (upper q b) := fun i =>
  inferInstanceAs (Decidable (b ≤ q.w i))

def Tail : Prop :=
  ∀ b : ℝ, (T.toSquareBlockProp (upper q b)).det ≠ 0

def mass (f : W → ℝ) (z : W → W → ℝ) :=
  (∀ i j, 0 ≤ z i j) ∧ (∀ i j, 0 < z i j → T i j ≠ 0) ∧
  (∀ i, ∑ j, z i j = f i) ∧ (∀ j, ∑ i, z i j = f j)

theorem tail_level (h : Tail q T) (b : ℝ) :
    ∃ z, mass T (fun i => if upper q b i then 1 else 0) z := by
  let S := {i : W // upper q b i}
  let A := T.toSquareBlockProp (upper q b)
  by_cases hs : Nonempty S
  · obtain ⟨σ,hn,_⟩ := pivots (p := uniform S) (M := A) ⟨h b,fun _ _ _ => le_rfl⟩
    let z := fun i j : W => if hj : upper q b j then
      if i = (σ ⟨j,hj⟩).val then (1:ℝ) else 0 else 0
    refine ⟨z,fun i j => ?_,fun i j hij => ?_,fun i => ?_,fun j => ?_⟩
    · unfold z
      split_ifs <;> simp
    · unfold z at hij
      split_ifs at hij with hj he <;> try simp at hij
      subst i
      exact hn ⟨j,hj⟩
    · by_cases hi : upper q b i
      · let x : S := σ.symm ⟨i,hi⟩
        have hx : σ x = ⟨i,hi⟩ := σ.apply_symm_apply _
        rw [sum_eq_single x.val]
        · simp [z,x.property,hx,hi]
        · intro j _ hj
          unfold z
          split_ifs with h he
          · exact (hj (congrArg Subtype.val (σ.injective
              (Subtype.ext (he.symm.trans (congrArg Subtype.val hx).symm))))).elim
          all_goals rfl
        · simp
      · simp only [hi,ite_false]
        apply sum_eq_zero
        intro j _
        unfold z
        split_ifs with hj he
        · exact (hi (he.symm ▸ (σ ⟨j,hj⟩).property)).elim
        all_goals rfl
    · by_cases hj : upper q b j <;> simp [z,hj]
  · have h0 (i : W) : ¬upper q b i := fun hi => hs ⟨⟨i,hi⟩⟩
    exact ⟨fun _ _ => 0, by simp [mass,h0]⟩

omit [DecidableEq W] in
theorem mass_step {f g : W → ℝ} {y z : W → W → ℝ}
    (hy : mass T f y) (hz : mass T g z) {d : ℝ} (hd : 0 ≤ d) :
    mass T (fun i => f i + d * g i) (fun i j => y i j + d * z i j) := by
  refine ⟨fun i j => add_nonneg (hy.1 i j) (mul_nonneg hd (hz.1 i j)),
    fun i j h hh => ?_,fun i => ?_,fun j => ?_⟩
  · have hy' := not_lt.mp fun h' => hy.2.1 i j h' hh
    have hz' := not_lt.mp fun h' => hz.2.1 i j h' hh
    exact h.not_ge (add_nonpos hy' (mul_nonpos_of_nonneg_of_nonpos hd hz'))
  · rw [sum_add_distrib,← mul_sum,hy.2.2.1,hz.2.2.1]
  · rw [sum_add_distrib,← mul_sum,hy.2.2.2,hz.2.2.2]

theorem tail_clipped (h : Tail q T) (s : Finset ℝ) (h0 : 0 ∈ s)
    (hs : ∀ i, q.w i ≤ s.max' ⟨0,h0⟩ → q.w i ∈ s) :
    ∃ z, mass T (fun i => min (q.w i) (s.max' ⟨0,h0⟩)) z := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let b := s.max' ⟨0,h0⟩
    have hb : b ∈ s := s.max'_mem _
    rcases (show 0 ≤ b from le_max' s _ h0).eq_or_lt with he | hp
    · refine ⟨fun _ _ => 0,?_⟩
      change mass T (fun i => min (q.w i) b) _
      simp [mass,← he,fun i => min_eq_right (q.nn i)]
    let t := s.erase b
    have ht : 0 ∈ t := mem_erase.mpr ⟨hp.ne,h0⟩
    let a := t.max' ⟨0,ht⟩
    have ha : a ∈ t := t.max'_mem _
    have hab : a < b := lt_of_le_of_ne (le_max' s _ (mem_erase.mp ha).2) (mem_erase.mp ha).1
    have ht' (i : W) (hi : q.w i ≤ a) : q.w i ∈ t :=
      mem_erase.mpr ⟨(hi.trans_lt hab).ne,hs i (hi.trans hab.le)⟩
    obtain ⟨y,hy⟩ := ih t (erase_ssubset hb) ht ht'
    obtain ⟨z,hz⟩ := tail_level q T h b
    have H := mass_step T hy hz (sub_nonneg.mpr hab.le)
    have he : (fun i => min (q.w i) b) =
        fun i => min (q.w i) a + (b-a) * (if upper q b i then 1 else 0) := by
      funext i
      rcases le_or_gt b (q.w i) with hi | hi
      · simp [upper,hi,min_eq_right (hab.le.trans hi)]
      · have hk : q.w i ≤ a :=
          le_max' t _ (mem_erase.mpr ⟨hi.ne,hs i hi.le⟩)
        simp [upper,hi.not_ge,min_eq_left hi.le,min_eq_left hk]
    change ∃ z, mass T (fun i => min (q.w i) b) z
    rw [he]
    exact ⟨_,H⟩

theorem tail_mass (h : Tail q T) : ∃ z, mass T q.w z := by
  let s := insert (0:ℝ) (univ.image q.w)
  have h0 : 0 ∈ s := mem_insert_self _ _
  have hs (i : W) : q.w i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have he (i : W) : min (q.w i) (s.max' ⟨0,h0⟩) = q.w i := min_eq_left (le_max' s _ (hs i))
  simpa only [he] using tail_clipped q T h s h0 (fun i _ => hs i)

theorem Adapted_tail {A : Matrix W W K} (h : Adapted q A) : Tail q A := by
  intro b
  have he := Matrix.twoBlockTriangular_det' A (upper q b)
    (fun i hi j hj => by
      by_contra hn
      exact hj (le_trans hi (h.2 i j hn)))
  exact (mul_ne_zero_iff.mp (he ▸ h.1)).1

omit [DecidableEq W] in
theorem upper_mul {A : Matrix W W K} (ha : ∀ i j, A i j ≠ 0 → q.w i ≤ q.w j)
    (b : ℝ) :
    (A * T).toSquareBlockProp (upper q b) =
      A.toSquareBlockProp (upper q b) * T.toSquareBlockProp (upper q b) := by
  ext i j
  change (A * T) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro k hk
    by_cases hz : A i.val k = 0
    · simp [hz]
    exact (hk ⟨⟨k,le_trans i.property (ha _ _ hz)⟩,rfl⟩).elim
  · intro k
    rfl

theorem tail_change {A B : Matrix W W K} (ha : Adapted q A) (hb : Adapted q B)
    (h : Tail q T) : Tail q (A * T * Bᵀ) := by
  intro b
  have he : A * T * Bᵀ = (B * (A * T)ᵀ)ᵀ := by simp
  rw [he]
  have htr (M : Matrix W W K) :
      Mᵀ.toSquareBlockProp (upper q b) = (M.toSquareBlockProp (upper q b))ᵀ := rfl
  rw [htr,upper_mul q _ hb.2,htr,upper_mul q _ ha.2,det_transpose,det_mul,
    det_transpose,det_mul]
  exact mul_ne_zero (Adapted_tail q hb b) (mul_ne_zero (Adapted_tail q ha b) (h b))

variable {I : Type} [Fintype I] [DecidableEq I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (g : W ≃ (∀ i, D i))

theorem tail_carries (h : Tail q T) (M : ∀ l, Matrix (Axis D l) (Axis D l) K)
    (hM : ∀ l, (M l).det ≠ 0)
    (hf : ∀ b i j, (∀ l, M (b,l) (g i l) (g j l) ≠ 0) → q.w i ≤ q.w j) :
    Carries (act (table g) (entries T) M) (marginals g q) := by
  have ha (b : Bool) : Adapted q (onWords g fun i => M (b,i)) :=
    ⟨onWords_det g (fun i => hM _),fun i j hij =>
      hf b i j (fun l => prod_ne_zero_iff.mp hij l (mem_univ _))⟩
  obtain ⟨z,hz,hn,hr,hc⟩ := tail_mass q (transformed g T M)
    (tail_change q T (ha true) (ha false) h)
  let r : Law (W × W) := {
    w := fun x => z x.1 x.2
    nn := fun x => hz _ _
    total := by rw [Fintype.sum_prod_type]; simp only [hr,q.total] }
  have h1 : r.map Prod.fst = q := by
    apply Law.ext_mean
    intro f
    rw [Law.mean_map,Law.mean,Fintype.sum_prod_type]
    simp only [r,← sum_mul,hr,Law.mean]
  have h2 : r.map Prod.snd = q := by
    apply Law.ext_mean
    intro f
    rw [Law.mean_map,Law.mean,Fintype.sum_prod_type,sum_comm]
    simp only [r,← sum_mul,hc,Law.mean]
  let f := fun x : W × W => joint g x.1 x.2
  refine ⟨r.map f,fun l => ?_,fun x hx => ?_⟩
  · rw [Law.map_map]
    rcases l with ⟨b,i⟩
    cases b
    · exact (Law.map_map r Prod.snd (fun w => g w i)).symm.trans (congrArg
        (fun s : Law W => s.map (fun w => g w i)) h2)
    · exact (Law.map_map r Prod.fst (fun w => g w i)).symm.trans (congrArg
        (fun s : Law W => s.map (fun w => g w i)) h1)
  · classical
    have hex : ∃ y, f y = x ∧ 0 < r.w y := by
      by_contra! h
      exact hx.not_ge (sum_nonpos (fun y _ => by
        split <;> first | exact h _ (by assumption) | exact le_rfl))
    obtain ⟨y,rfl,hy⟩ := hex
    exact (act_table g T M y.1 y.2).symm ▸ hn _ _ hy

/-- Word weights are products of their one-coordinate marginals. -/
def Independent : Prop :=
  ∀ x, q.w x = ∏ i, (marginals g q (true,i)).w (g x i)

variable {W' : Type} [Fintype W'] [DecidableEq W']
    {D' : I → Type} [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)]
    (r : Law W') (S : Matrix W' W' K) (g' : W' ≃ (∀ i, D' i))

omit [DecidableEq W] [DecidableEq I] [∀ i, DecidableEq (D i)]
    [DecidableEq W'] [∀ i, DecidableEq (D' i)] in
theorem independent_grouped (hq : Independent q g) (hr : Independent r g') :
    Independent (q.prod r) (grouped g g') := by
  intro i
  have he (l : I) : marginals (grouped g g') (q.prod r) (true,l) =
      (marginals g q (true,l)).prod (marginals g' r (true,l)) :=
    Law.map_prod q r (fun x => g x l) (fun x => g' x l)
  simp only [he]
  simp only [Law.prod,prod_mul_distrib]
  rw [hq i.1,hr i.2]
  rfl

theorem weighted (hT : Adapted q T) (hq : Independent q g) :
    FlagBalance (table g) (entries T) (marginals g q) := by
  intro M hM
  refine tail_carries _ _ _ (Adapted_tail _ hT) M (fun l => (hM l).1) ?_
  intro b i j hij
  rw [hq i,hq j]
  exact prod_le_prod₀ (fun l _ => (marginals g q (true,l)).nn (g i l))
    (fun l _ => (hM (b,l)).2 (g i l) (g j l) (hij l))

/-- Weighted product theorem for invertible adapted flattenings. In particular
both flattenings may be nonsingular diagonal matrices and both word laws
arbitrary product measures. All product ties can be mixed. -/
theorem mixed_weighted (hT : Adapted q T) (hS : Adapted r S)
    (hq : Independent q g) (hr : Independent r g') :
    FlagBalance ((table g).prod (table g')) (fun x => entries T x.1 * entries S x.2)
      (fun l => (marginals g q l).prod (marginals g' r l)) := by
  intro N hN
  have ha : Adapted (q.prod r) (Matrix.kronecker T S) := by
    constructor
    · rw [Matrix.kronecker,Matrix.det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ hT.1) (pow_ne_zero _ hS.1)
    · intro i j hij
      change T i.1 j.1 * S i.2 j.2 ≠ 0 at hij
      obtain ⟨ht,hs⟩ := mul_ne_zero_iff.mp hij
      exact mul_le_mul (hT.2 _ _ ht) (hS.2 _ _ hs) (r.nn _) (q.nn _)
  have he : marginals (grouped g g') (q.prod r) =
      fun l => (marginals g q l).prod (marginals g' r l) := by
    funext l
    exact Law.map_prod q r (fun x => g x l.2) (fun x => g' x l.2)
  rw [act_grouped,← he]
  exact weighted (q.prod r) (Matrix.kronecker T S) (grouped g g') ha
    (independent_grouped q g r g' hq hr) N (by rwa [he])

#print axioms tail_mass
#print axioms tail_change
#print axioms tail_carries
#print axioms weighted
#print axioms independent_grouped
#print axioms mixed_weighted
end
end SmithMixed.Rank
