import SmithTensorPair

/-! Reduction of the unrestricted filtered product law to detection
of a single rationally flagged tensor by large permutation witnesses. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset Filter Topology
noncomputable section

variable {K L E E' I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype E']
    {A A' : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (A' l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (A' l)]
    {t : Chart E A} {s : Chart E' A'} {c : I → E → K} {d : J → E' → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (A' l)}

/-- This input concerns just one family and its own word spaces. It asks
for nonvanishing and linear identities, without quantifying over products,
other tensors, basis changes, or covering subspaces. -/
def Detection (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n : ℕ in atTop, d ∣ n →
    ∃ (j : Word n I) (F : ∀ l, Word n (A l) → K),
      pairing (tensorChart n t) (tensorCoeff n c j) F ≠ 0 ∧
      ∀ l, Witness (words n (p l)) (F l) shift (r^n)

/-- The single representation-theoretic input needed for all dimensions
of a given list of active legs. -/
def RationalDetection (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → Detection t c p

theorem simultaneous {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {P Q R : ℕ → Prop} (hp : ∀ᶠ n in atTop, d ∣ n → P n)
    (hq : ∀ᶠ n in atTop, e ∣ n → Q n) (hr : ∀ᶠ n in atTop, R n) :
    ∃ n, P n ∧ Q n ∧ R n := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hp.and (hq.and hr))
  obtain ⟨h,h',h''⟩ := hn (n * (d*e)) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd he))
  exact ⟨_,h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
    h' (dvd_mul_of_dvd_right (dvd_mul_left _ _) _),h''⟩

theorem separation_rate {ρ : ℝ} (h : 0 < ρ) (h' : ρ < 1) (a : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, a * ρ^n < r^n * r^n := by
  let r := (1+ρ)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have he : ρ < r*r := by dsimp [r]; nlinarith [sq_pos_of_pos (sub_pos.mpr h')]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg h.le (mul_pos hr hr).le)
    ((div_lt_one (mul_pos hr hr)).mpr he)).const_mul a
  rw [mul_zero] at ht
  refine ⟨r,hr,by dsimp [r]; linarith,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change a * (ρ / (r*r))^n < 1 at hn
  rwa [div_pow,mul_pow,← mul_div_assoc,div_lt_one (by positivity)] at hn

theorem Detection.product [Nonempty L] (hp : ∀ l i, 0 < (p l).w i)
    (hq : ∀ l i, 0 < (q l).w i) (h : Detection t c p) (h' : Detection s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  by_contra hn
  obtain ⟨ρ,hρ,hρ',hcheap⟩ := cheap_powers
    (fun l i => mul_pos (hp l i.1) (hq l i.2)) hn
  obtain ⟨r,hr,hr',he⟩ := separation_rate hρ hρ' (Fintype.card L)
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := h'
  obtain ⟨n,⟨j,F,hF,hf⟩,⟨k,G,hG,hg⟩,hh⟩ :=
    simultaneous ha hb (ha' r hr hr') (hb' r hr hr') he
  obtain ⟨M,z,hm,hz,hu⟩ := hcheap n
  have hpair := pairing_pair t s c d j k F G
  have hl := obstruction (σ := fun _ => shuffle) hm
    (fun a => hu _ (admissible_shuffle hm a))
    (hpair.trans_ne (mul_ne_zero hF hG))
    (fun l => (hf l).pair (pow_nonneg hr.le n) (hg l))
  exact hh.not_ge (hl.trans hz)

theorem empty_active [IsEmpty L] (h : Balanced t c p) : ∃ j, ∑ e, c j e ≠ 0 := by
  obtain ⟨r,_,hs⟩ := h (fun _ => 1) (fun l => isEmptyElim l)
  have he : ∃ x, 0 < r.w x := by
    by_contra! h
    have hh := sum_nonpos (s := univ) (f := r.w) (fun x _ => h x)
    rw [r.total] at hh
    exact one_pos.not_ge hh
  obtain ⟨x,hx⟩ := he
  obtain ⟨j,hj⟩ := active.mp (hs x hx)
  exact ⟨j,by simpa [act] using hj⟩

theorem empty_product [IsEmpty L] (h : Balanced t c p) (h' : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  obtain ⟨j,hj⟩ := empty_active h
  obtain ⟨k,hk⟩ := empty_active h'
  intro M _
  apply carries_iff.mpr
  intro z b hb
  let x : ∀ l, A l × A' l := fun l => isEmptyElim l
  have hh : act (t.prod s) (times c d (j,k)) M x ≠ 0 := by
    simpa [act,times,Fintype.sum_prod_type,Finset.sum_mul_sum] using mul_ne_zero hj hk
  simpa using hb _ (active.mpr ⟨(j,k),hh⟩)

/-- Pointwise limits of balanced marginals are balanced even when
their levels merge. No strict positivity or rationality is used. -/
theorem joint_limit {q : ℕ → ∀ l, A l → ℝ}
    (hl : ∀ l i, Tendsto (fun n => q n l i) atTop (𝓝 ((p l).w i)))
    (hb : ∀ᶠ n in atTop, ∃ r : ∀ l, Law (A l),
      (∀ l i, (r l).w i = q n l i) ∧ Balanced t c r) :
    Balanced t c p := by
  intro M hM
  apply carries_iff.mpr
  intro z b h
  by_contra! hlt
  have hh : ∀ᶠ n in atTop, ∀ σ : ∀ l, Equiv.Perm (A l),
      (∀ l i, (p l).w (σ l i) = (p l).w i) →
      (∑ l, ∑ i, q n l i * z l (σ l i)) < b := by
    refine eventually_all.mpr fun σ => ?_
    by_cases hs : ∀ l i, (p l).w (σ l i) = (p l).w i
    · have he (l : L) : (∑ i, (p l).w i * z l (σ l i)) = (p l).mean (z l) := by
        simpa only [hs,Law.mean] using
          Equiv.sum_comp (σ l) (fun i => (p l).w i * z l i)
      have ht : Tendsto (fun n => ∑ l, ∑ i, q n l i * z l (σ l i)) atTop
          (𝓝 (∑ l, ∑ i, (p l).w i * z l (σ l i))) :=
        tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun i _ =>
          (hl l i).mul_const _
      simp only [he] at ht
      exact ((tendsto_order.1 ht).2 b hlt).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ h' => (hs h').elim
  obtain ⟨n,ho,⟨r,hr,hf⟩,hh'⟩ := ((eventual_order hl).and (hb.and hh)).exists
  choose N σ hs hz hd he using fun l => split (hM l) (z l) (q n l) (ho l)
  have ha (l : L) : Adapted (r l) (N l * M l) := by
    refine ⟨hd l,fun i j hij => ?_⟩
    rw [hr,hr]
    exact he l i j hij
  have hhx : ∀ x, union t c (fun l => N l * M l) x ≠ 0 →
      b ≤ ∑ l, z l (σ l (x l)) := by
    intro x hx
    obtain ⟨j,hj⟩ := active.mp hx
    exact test_change (t := t) (c := c j) (fun y hy => h y (active.mpr ⟨j,hy⟩)) hz x hj
  have ht := (hf _ ha).test (fun l i => z l (σ l i)) b hhx
  simp only [Law.mean,hr] at ht
  exact (hh' σ hs).not_ge ht

variable {D : ℕ → (ℝ →ₗ[ℚ] ℚ)} (h1 : ∀ᶠ n in atTop, D n 1 = 1)
    (hD : ∀ x : ℝ, Tendsto (fun n => (D n x : ℝ)) atTop (𝓝 x))

include h1 hD in
theorem joint_approx (hp : ∀ l i, 0 < (p l).w i) (h : Balanced t c p) :
    ∀ᶠ n in atTop, ∃ p', At (D n) p p' ∧ Rational p' ∧
      (∀ l i, 0 < (p' l).w i) ∧ Balanced t c p' := by
  filter_upwards [eventual_positive h1 hD hp,eventual_all_carries h1 hD p K] with n he hh
  obtain ⟨p',hp',hr,hn,ho⟩ := he
  refine ⟨p',hp',hr,hn,fun M hM => hh _ hp' _ (h M fun l => ?_)⟩
  exact ⟨(hM l).1,fun i j hij =>
    le_of_not_gt fun h' => (ho l j i h').not_ge ((hM l).2 i j hij)⟩


/-- The full filtered product theorem, conditional only on the indicated
one-factor hypothesis at rational laws. No assumption on exposed heights,
tie coincidences or separation of the two product slots. -/
theorem RationalDetection.product [Fintype I] [Fintype J] (hdet : RationalDetection K L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (h : Balanced t c p) (h' : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  cases isEmpty_or_nonempty L with
  | inl he => exact empty_product h h'
  | inr hn =>
    obtain ⟨φ,h1,hφ⟩ := rational_maps
    refine joint_limit (p := paired p q) (q := fun n l x =>
      (φ n ((p l).w x.1) : ℝ) * (φ n ((q l).w x.2) : ℝ))
      (fun l x => (hφ ((p l).w x.1)).mul (hφ ((q l).w x.2))) ?_
    filter_upwards [joint_approx h1 hφ hp h,joint_approx h1 hφ hq h'] with n hu hv
    obtain ⟨p',hp',hrp,hnp,hu⟩ := hu
    obtain ⟨q',hq',hrq,hnq,hv⟩ := hv
    have H := hdet I E A t c p' hrp hnp hu
    have G := hdet J E' A' s d q' hrq hnq hv
    refine ⟨paired p' q',?_,H.product hnp hnq G⟩
    intro l x
    unfold At at hp' hq'
    simp only [paired,Law.prod,hp',hq']

#print axioms Detection.product
#print axioms empty_product
#print axioms joint_limit
#print axioms RationalDetection.product
end
end SmithMixed.Flag.Joint
