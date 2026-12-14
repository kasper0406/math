import SmithLiftInvariant

/-! A rational law on each leg can be sampled exactly from the
support of any real joint distribution with these marginals. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset Filter
noncomputable section

variable {L E : Type} [Fintype L] [Fintype E] {A : L → Type} [∀ l, Fintype (A l)]
    {t : Chart E A} {p : ∀ l, Law (A l)} {q : Law E}

omit [Fintype L] in
theorem rational_joint (hr : Rational p) (h : ∀ l, q.map (t.ix l) = p l) :
    ∃ r : Law E, (∀ e, ∃ d : ℚ, r.w e = d) ∧ (∀ l, r.map (t.ix l) = p l) ∧
      ∀ e, 0 < r.w e → 0 < q.w e := by
  obtain ⟨D,h₁,hD⟩ := rational_maps
  obtain ⟨k,hk,r,he⟩ := (h₁.and (approximate_law h₁ hD q)).exists
  refine ⟨r,fun e => ⟨_,he e⟩,fun l => ?_,fun e hp => ?_⟩
  · apply Law.ext_mean
    intro f
    unfold Law.mean
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨d,hd⟩ := hr l i
    rw [mapped_law _ he,h,hd]
    have hu : D k (d:ℝ) = d := by
      simpa [hk] using (D k).map_smul d (1:ℝ)
    rw [hu]
  apply (q.nn e).lt_of_ne
  intro hz
  rw [he,← hz,map_zero,Rat.cast_zero] at hp
  exact lt_irrefl _ hp

omit [Fintype L] in
theorem multiplicity (q : Law E) (h : ∀ e, ∃ d : ℚ, q.w e = d) :
    ∃ (N : ℕ) (m : E → ℕ), 0 < N ∧ (∀ i, (m i : ℝ) = N * q.w i) ∧
      ∑ i, m i = N := by
  choose r hr using h
  let d := fun i => (r i).den
  let N := ∏ i, d i
  have hn : 0 < N := prod_pos fun i _ => Rat.den_pos _
  have hex (i : E) : ∃ n : ℕ, (n : ℝ) = N * q.w i := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem d (mem_univ i)
    let z := (k:ℤ) * (r i).num
    have hz : (z:ℝ) = N * q.w i := by
      change N = (r i).den * k at hk
      rw [hr,hk,Nat.cast_mul,mul_comm _ (k : ℝ),mul_assoc]
      have he := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num (r i))
      simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at he
      simp only [z,Int.cast_mul,Int.cast_natCast,he]
    have hh : (0:ℝ) ≤ z := hz.symm ▸ mul_nonneg (Nat.cast_nonneg _) (q.nn i)
    exact ⟨z.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hh),hz]⟩
  choose m hm using hex
  refine ⟨N,m,hn,hm,?_⟩
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum,hm,← mul_sum,q.total,mul_one]

omit [Fintype L] in
theorem sample [∀ l, DecidableEq (A l)] (hr : Rational p) (h : ∀ l, q.map (t.ix l) = p l) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : Word n E, (∀ k, 0 < q.w (x k)) ∧
      ∀ l i, ((places ((tensorChart n t).ix l x) i).card : ℝ) = n * (p l).w i := by
  classical
  obtain ⟨r,hr',hm,hs⟩ := rational_joint hr h
  obtain ⟨n,m,hn,he,ht⟩ := multiplicity r hr'
  let a := (Fintype.equivFinOfCardEq (α := BlockWord.Cells m)
    ((BlockWord.cells_card m).trans ht)).symm
  let x := fun k => (a k).1
  refine ⟨n,hn,x,fun k => hs _ ?_,fun l i => ?_⟩
  · have hh := (a k).2.isLt
    have hh' : (0:ℝ) < m (x k) := by exact_mod_cast Nat.zero_le _ |>.trans_lt hh
    rw [he] at hh'
    exact pos_of_mul_pos_right hh' (Nat.cast_nonneg _)
  rw [← hm,places,card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change (∑ k, if t.ix l (a k).1 = i then (1:ℝ) else 0) = _
  rw [Equiv.sum_comp a (fun s => if t.ix l s.1 = i then (1:ℝ) else 0)]
  rw [Fintype.sum_sigma]
  change (∑ e, ∑ _ : Fin (m e), if t.ix l e = i then (1:ℝ) else 0) = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,Law.map,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases hh : t.ix l e = i <;> simp [hh]

#print axioms sample
end
end SmithMixed.Flag.Joint.Highest
