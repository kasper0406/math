import SmithFlagDual

/-! On exposed product faces the only balance input needed concerns
separate pairs of levels. The proof resolves collisions between different
pairs having equal product probabilities. -/
namespace SmithMixed.Flag
open Price Finset Matrix
noncomputable section

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def key (p : Law I) (r : Law J) (i : I × J) :=
  toLex ((p.prod r).w i,p.w i.1)

def trim (p : Law I) (r : Law J) (M : Matrix (I × J) (I × J) K) :
    Matrix (I × J) (I × J) K :=
  Matrix.of fun i j =>
    if p.w i.1 = p.w j.1 ∧ r.w i.2 = r.w j.2 then M i j else 0

omit [DecidableEq I] [DecidableEq J] in
theorem trim_entry {p : Law I} {r : Law J} {M : Matrix (I × J) (I × J) K} {i j : I × J}
    (h : trim p r M i j ≠ 0) : p.w i.1 = p.w j.1 ∧ r.w i.2 = r.w j.2 := by
  by_contra hn
  exact h (by simp [trim,hn])

omit [DecidableEq I] [DecidableEq J] in
theorem primary {p : Law I} {r : Law J} {i j : I × J} (h : key p r i ≤ key p r j) :
    (p.prod r).w i ≤ (p.prod r).w j :=
  le_of_not_gt fun h' => h.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl h'))

omit [DecidableEq I] [DecidableEq J] in
theorem secondary {p : Law I} {r : Law J} {i j : I × J} (h : key p r i ≤ key p r j)
    (he : (p.prod r).w i = (p.prod r).w j) : p.w i.1 ≤ p.w j.1 :=
  le_of_not_gt fun h' => h.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨he.symm,h'⟩))

omit [DecidableEq I] [DecidableEq J] in
theorem right_eq {p : Law I} {r : Law J} (hp : ∀ i, 0 < p.w i) {i j : I × J}
    (h : (p.prod r).w i = (p.prod r).w j) (he : p.w i.1 = p.w j.1) :
    r.w i.2 = r.w j.2 := by
  change p.w i.1 * r.w i.2 = p.w j.1 * r.w j.2 at h
  rw [he] at h
  exact mul_left_cancel₀ (hp _).ne' h

omit [DecidableEq I] in
theorem perm_eq (g : I → ℝ) (σ : Equiv.Perm I) (h : ∀ i, g (σ i) ≤ g i) (i : I) :
    g (σ i) = g i := by
  by_contra hn
  exact (sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,(h i).lt_of_ne hn⟩).ne
    (Equiv.sum_comp σ g)

theorem trim_block {p : Law I} {r : Law J} {M : Matrix (I × J) (I × J) K}
    (hp : ∀ i, 0 < p.w i) (hd : M.det ≠ 0)
    (hM : ∀ i j, M i j ≠ 0 → key p r i ≤ key p r j) :
    PairBlock p r (trim p r M) := by
  refine ⟨?_,fun i j h => trim_entry h⟩
  suffices hh : (trim p r M).det = M.det by rwa [hh]
  rw [det_apply,det_apply]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hn : ∀ i, M (σ i) i ≠ 0
  · have hg := perm_eq (p.prod r).w σ (fun i => primary (hM _ _ (hn i)))
    have hl := perm_eq (fun i => p.w i.1) σ (fun i => secondary (hM _ _ (hn i)) (hg i))
    have hr (i : I × J) := right_eq hp (hg i) (hl i)
    simp only [trim,Matrix.of_apply,hl,hr,and_self,ite_true]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hz : trim p r M (σ i) i = 0 := by simp [trim,hi]
    rw [prod_eq_zero (f := fun j => trim p r M (σ j) j) (mem_univ i) hz,
        prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi]

variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]

theorem rigid {p : ∀ l, Law (A l)} {a : L → ℝ}
    (hp : ∀ l i, 0 < (p l).w i) (ha : ∀ l, 0 < a l)
    {x y : ∀ l, A l} (hx : height p a x = target p a)
    (hy : height p a y ≤ target p a) (hle : ∀ l, (p l).w (x l) ≤ (p l).w (y l)) :
    ∀ l, (p l).w (x l) = (p l).w (y l) := by
  intro i
  by_contra hn
  have hh : height p a x < height p a y :=
    sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (Real.log_le_log (hp l _) (hle l))
      (ha l).le) ⟨i,mem_univ _,mul_lt_mul_of_pos_left
        (Real.log_lt_log (hp i _) ((hle i).lt_of_ne hn)) (ha i)⟩
  exact (hh.trans_le hy).ne hx

theorem same_height {p : ∀ l, Law (A l)} {a : L → ℝ}
    {x y : ∀ l, A l} (he : ∀ l, (p l).w (x l) = (p l).w (y l)) :
    height p a x = height p a y := by simp only [height,he]

variable {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {a : L → ℝ}
    {t : Chart E A} {s : Chart F B} {c : E → K} {d : F → K}
    {M : ∀ l, Matrix (A l × B l) (A l × B l) K}
    {x : ∀ l, A l × B l}

def paired (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l)) (l : L) := (p l).prod (r l)

def trimmed (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l))
    (M : ∀ l, Matrix (A l × B l) (A l × B l) K) (l : L) := trim (p l) (r l) (M l)

def topAct (t : Chart E A) (s : Chart F B) (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l))
    (a : L → ℝ) (c : E → K) (d : F → K) (M : ∀ l, Matrix (A l × B l) (A l × B l) K) :=
  act (t.prod s) (fun u => face t p a c u.1 * face s r a d u.2) (trimmed p r M)

omit [Fintype L] [Fintype E] [Fintype F] in
theorem trim_imp {u : E × F} (h : ∀ l, trimmed p r M l (x l) ((t.prod s).ix l u) ≠ 0) :
    (∀ l, (p l).w (x l).1 = (p l).w (t.ix l u.1)) ∧
    (∀ l, (r l).w (x l).2 = (r l).w (s.ix l u.2)) :=
  ⟨fun l => (trim_entry (h l)).1,fun l => (trim_entry (h l)).2⟩

omit [Fintype E] in
theorem face_tight {e : E} (h : face t p a c e ≠ 0) :
    height p a (tuple t e) = target p a := by
  by_contra hn
  exact h (by simp [face,hn])

theorem top_tight (hx : topAct t s p r a c d M x ≠ 0) :
    height p a (fun l => (x l).1) = target p a ∧
    height r a (fun l => (x l).2) = target r a := by
  obtain ⟨u,_,h⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hcd,hm⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hcd
  obtain ⟨hp,hr⟩ := trim_imp (p := p) (r := r) (M := M) (x := x) (t := t) (s := s)
    (u := u) fun l => prod_ne_zero_iff.mp hm l (mem_univ _)
  exact ⟨(same_height hp).trans (face_tight hc),(same_height hr).trans (face_tight hd)⟩

variable (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l i, 0 < (r l).w i)
    (ha : ∀ l, 0 < a l)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (hs : ∀ f, height r a (tuple s f) ≤ target r a)
    (hM : ∀ l i j, M l i j ≠ 0 → key (p l) (r l) i ≤ key (p l) (r l) j)

include hp hr ha ht hs hM
omit [Fintype E] [Fintype F] in
theorem active_pair {u : E × F}
    (hx : height p a (fun l => (x l).1) = target p a)
    (hy : height r a (fun l => (x l).2) = target r a)
    (hn : ∀ l, M l (x l) ((t.prod s).ix l u) ≠ 0) :
    (∀ l, (p l).w (x l).1 = (p l).w (t.ix l u.1)) ∧
    (∀ l, (r l).w (x l).2 = (r l).w (s.ix l u.2)) := by
  have he : height (paired p r) a x = target (paired p r) a := by
    unfold paired
    rw [target_prod p r a hp hr,← hx,← hy]
    simp only [height,Law.prod,Real.log_mul (hp _ _).ne' (hr _ _).ne',mul_add,sum_add_distrib]
  have hb : height (paired p r) a (tuple (t.prod s) u) ≤ target (paired p r) a := by
    unfold paired
    rw [height_prod hp hr,target_prod p r a hp hr]
    exact add_le_add (ht _) (hs _)
  have hg := rigid (p := paired p r) (fun l i => mul_pos (hp l _) (hr l _)) ha he hb
    (fun l => primary (hM l _ _ (hn l)))
  have hl := rigid hp ha hx (ht u.1) (fun l => secondary (hM l _ _ (hn l)) (hg l))
  exact ⟨hl,fun l => right_eq (hp l) (hg l) (hl l)⟩

/-- A nonzero entry on the separately trimmed faces is unchanged even in
the presence of triangular changes between distinct pairs of levels. -/
theorem top_survives (hx : topAct t s p r a c d M x ≠ 0) :
    act (t.prod s) (fun u => c u.1 * d u.2) M x ≠ 0 := by
  classical
  obtain ⟨hl,hh⟩ := top_tight hx
  suffices he : topAct t s p r a c d M x =
      act (t.prod s) (fun u => c u.1 * d u.2) M x by exact he ▸ hx
  refine sum_congr rfl fun u _ => ?_
  by_cases hn : ∀ l, M l (x l) ((t.prod s).ix l u) ≠ 0
  · obtain ⟨he,hf⟩ := active_pair hp hr ha ht hs hM hl hh hn
    have h1 : height p a (tuple t u.1) = target p a :=
      (same_height he).symm.trans hl
    have h2 : height r a (tuple s u.2) = target r a :=
      (same_height hf).symm.trans hh
    simp only [face,h1,h2,ite_true,trimmed,trim,Matrix.of_apply,Chart.prod,he,hf,and_self]
  · push Not at hn
    obtain ⟨l,hz⟩ := hn
    have ht' : trimmed p r M l (x l) ((t.prod s).ix l u) = 0 := by
      simp [trimmed,trim,hz]
    rw [prod_eq_zero (f := fun l => trimmed p r M l (x l) ((t.prod s).ix l u))
          (mem_univ l) ht',
      prod_eq_zero (f := fun l => M l (x l) ((t.prod s).ix l u)) (mem_univ l) hz,
      mul_zero,mul_zero]

omit hM
variable [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]

/-- The reduction from arbitrary mixed adapted changes to separate pair
blocks on the two exposed faces. -/
theorem of_pair_balance
    (hb : PairBalance t s (face t p a c) (face s r a d) p r) :
    FlagBalance (t.prod s) (fun u => c u.1 * d u.2) (paired p r) := by
  apply (refine_iff (a := fun l => key (p l) (r l))
    (fun _ _ _ h => Prod.Lex.toLex_lt_toLex.mpr (.inl h))).mpr
  intro N hN
  obtain ⟨q,hq,hc⟩ := hb (trimmed p r N)
    (fun l => trim_block (hp l) (hN l).1 (hN l).2)
  exact ⟨q,hq,fun y hy => top_survives hp hr ha ht hs (fun l => (hN l).2) (hc y hy)⟩

omit ht hs
variable {q : Law E} {u : Law F}
    (hm : ∀ l, q.map (t.ix l) = p l) (hn : ∀ l, u.map (s.ix l) = r l)
    (htt : Top t p q a) (hss : Top s r u a)
include hm hn htt hss

/-- Under tightness, product balance is equivalent to balance of the
two faces tested inside separate pairs of probability levels. -/
theorem pair_iff :
    FlagBalance (t.prod s) (fun y => c y.1 * d y.2) (paired p r) ↔
    PairBalance t s (face t p a c) (face s r a d) p r := by
  refine ⟨fun h N hN => ?_,of_pair_balance hp hr ha (htt.bound hm) (hss.bound hn)⟩
  apply (mixed_flag_iff hp ha hr hn hm htt hss c d).mp h N
  intro l
  refine ⟨(hN l).1,fun i j hij => ?_⟩
  obtain ⟨hx,hy⟩ := (hN l).2 i j hij
  simp only [Law.prod,hx,hy]

/-- A conditional product theorem. Only the separate-block implication
of Barez, Lemma 4.1 on these two faces is supplied as a hypothesis. -/
theorem of_block_product (hc : FlagBalance t c p) (hd : FlagBalance s d r)
    (hpair : BlockBalance t (face t p a c) p → BlockBalance s (face s r a d) r →
      PairBalance t s (face t p a c) (face s r a d) p r) :
    FlagBalance (t.prod s) (fun y => c y.1 * d y.2) (paired p r) := by
  exact (pair_iff hp hr ha hm hn htt hss).mpr (hpair
    ((flag_iff_block hp ha (htt.bound hm) c).mp hc)
    ((flag_iff_block hr ha (hss.bound hn) d).mp hd))

#print axioms trim_block
#print axioms active_pair
#print axioms top_survives
#print axioms of_pair_balance
#print axioms pair_iff
#print axioms of_block_product
end
end SmithMixed.Flag
