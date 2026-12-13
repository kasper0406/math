import SmithMixed

/-! Reduction to tied blocks on an exposed support face.
The assertion is conditional on tightness of a law on the input support.
No injectivity of probability profiles is needed. -/
namespace SmithMixed
open Price Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Retain all entries within a level, including arbitrary off-diagonal entries. -/
def grade (p : Law I) (M : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if p.w i = p.w j then M i j else 0

def Block (p : Law I) (M : Matrix I I K) : Prop :=
  M.det ≠ 0 ∧ ∀ i j, M i j ≠ 0 → p.w i = p.w j

theorem Block.adapted {p : Law I} {M : Matrix I I K} (h : Block p M) :
    Adapted p M := ⟨h.1,fun i j hij => (h.2 i j hij).le⟩

omit [DecidableEq I] in
theorem grade_entry {p : Law I} {M : Matrix I I K} {i j : I}
    (h : grade p M i j ≠ 0) : p.w i = p.w j := by
  by_contra hn
  exact h (by simp [grade,hn])

theorem Adapted.det_grade {p : Law I} {M : Matrix I I K} (h : Adapted p M) :
    (grade p M).det = M.det := by
  rw [Matrix.det_apply,Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hn : ∀ i, M (σ i) i ≠ 0
  · have hle (i : I) := h.2 _ _ (hn i)
    have he (i : I) : p.w (σ i) = p.w i := by
      by_contra he
      exact (sum_lt_sum (fun j _ => hle j)
        ⟨i,mem_univ _,(hle i).lt_of_ne he⟩).ne (Equiv.sum_comp σ p.w)
    simp only [grade,Matrix.of_apply,he,ite_true]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hz : grade p M (σ i) i = 0 := by simp [grade,hi]
    rw [prod_eq_zero (f := fun j => grade p M (σ j) j) (mem_univ i) hz,
        prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi]

theorem Adapted.block {p : Law I} {M : Matrix I I K} (h : Adapted p M) :
    Block p (grade p M) :=
  ⟨h.det_grade ▸ h.1,fun _ _ hij => grade_entry hij⟩

variable {L E F : Type} [Fintype L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]

def height (p : ∀ l, Law (A l)) (a : L → ℝ) (x : ∀ l, A l) : ℝ :=
  ∑ l, a l * Real.log ((p l).w (x l))

def target (p : ∀ l, Law (A l)) (a : L → ℝ) : ℝ :=
  ∑ l, (p l).mean (fun i => a l * Real.log ((p l).w i))

theorem mean_height {p : ∀ l, Law (A l)} {q : Law E} {f : E → ∀ l, A l}
    (hm : ∀ l, q.map (fun e => f e l) = p l) (a : L → ℝ) :
    q.mean (fun e => height p a (f e)) = target p a := by
  unfold height target
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  exact (Law.mean_map q (fun e => f e l) (fun i => a l * Real.log ((p l).w i))).symm.trans
    (congrArg (fun r : Law (A l) => r.mean (fun i => a l * Real.log ((p l).w i))) (hm l))

def tuple (t : Chart E A) (e : E) (l : L) := t.ix l e

theorem Top.bound {t : Chart E A} {p : ∀ l, Law (A l)} {a : L → ℝ} {q : Law E}
    (ht : Top t p q a) (hm : ∀ l, q.map (t.ix l) = p l) (e : E) :
    height p a (tuple t e) ≤ target p a := by
  rw [← mean_height (f := tuple t) hm a]
  exact (q.mean_const _).symm.le.trans (q.mean_mono fun f hf => ht f hf e)

/-- Project to the face where the marginal log score equals its target. -/
def face (t : Chart E A) (p : ∀ l, Law (A l)) (a : L → ℝ) (c : E → K) (e : E) :=
  if height p a (tuple t e) = target p a then c e else 0

def blocks (p : ∀ l, Law (A l)) (M : ∀ l, Matrix (A l) (A l) K) (l : L) :=
  grade (p l) (M l)

variable [∀ l, DecidableEq (A l)]
    {t : Chart E A} {p : ∀ l, Law (A l)} {a : L → ℝ} {M : ∀ l, Matrix (A l) (A l) K}
    (hp : ∀ l i, 0 < (p l).w i) (ha : ∀ l, 0 < a l)
    (ht : ∀ e, height p a (tuple t e) ≤ target p a)
    (hM : ∀ l, Adapted (p l) (M l))

include hp ha ht hM
omit [Fintype E] in
theorem active_bound {x : ∀ l, A l} {e : E}
    (h : (∏ l, M l (x l) (t.ix l e)) ≠ 0) :
    height p a x ≤ target p a ∧
    (height p a x = target p a → ∀ l, (p l).w (x l) = (p l).w (t.ix l e)) := by
  have hw (l : L) := (hM l).2 _ _ ((prod_ne_zero_iff.mp h) l (mem_univ _))
  have hl (l : L) := mul_le_mul_of_nonneg_left
    (Real.log_le_log (hp l _) (hw l)) (ha l).le
  refine ⟨(sum_le_sum (fun l _ => hl l)).trans (ht e), fun hx l => ?_⟩
  by_contra hn
  have hlt : height p a x < height p a (tuple t e) :=
    sum_lt_sum (fun j _ => hl j) ⟨l,mem_univ _,mul_lt_mul_of_pos_left
      (Real.log_lt_log (hp l _) ((hw l).lt_of_ne hn)) (ha l)⟩
  exact (hlt.trans_le (ht e)).ne hx

theorem act_bound {c : E → K} {x : ∀ l, A l} (hx : act t c M x ≠ 0) :
    height p a x ≤ target p a := by
  by_contra hn
  apply hx
  refine sum_eq_zero fun e _ => ?_
  by_contra hnz
  exact hn (active_bound hp ha ht hM (mul_ne_zero_iff.mp hnz).2).1

/-- On the exposed face, strict changes of probability level contribute
nothing. This equality is coefficient-wise and allows cancellation in ties. -/
theorem act_face (c : E → K) (x : ∀ l, A l) :
    act t (face t p a c) (blocks p M) x =
      if height p a x = target p a then act t c M x else 0 := by
  by_cases hx : height p a x = target p a
  · simp only [hx,ite_true]
    refine sum_congr rfl fun e _ => ?_
    by_cases hw : ∀ l, (p l).w (x l) = (p l).w (t.ix l e)
    · have he : height p a (tuple t e) = target p a := by
        simpa only [height,hw,tuple] using hx
      simp only [face,he,ite_true,blocks,grade,Matrix.of_apply,hw]
    · have hz : (∏ l, M l (x l) (t.ix l e)) = 0 := by
        by_contra hn
        exact hw ((active_bound hp ha ht hM hn).2 hx)
      have hz' : (∏ l, blocks p M l (x l) (t.ix l e)) = 0 := by
        by_contra hn
        exact hw fun l => grade_entry ((prod_ne_zero_iff.mp hn) _ (mem_univ l))
      rw [hz,hz',mul_zero,mul_zero]
  · simp only [hx,ite_false]
    refine sum_eq_zero fun e _ => ?_
    by_contra hn
    obtain ⟨hc,hm⟩ := mul_ne_zero_iff.mp hn
    have hw (l : L) := grade_entry (p := p l) (M := M l)
      ((prod_ne_zero_iff.mp hm) l (mem_univ l))
    have he : height p a (tuple t e) = target p a := by
      by_contra he
      exact hc (by simp [face,he])
    apply hx
    simpa only [height,hw,tuple] using he

omit hp ha ht hM
omit [DecidableEq I] in
theorem mean_tight {q : Law I} {f : I → ℝ} {b : ℝ} (he : q.mean f = b)
    (hb : ∀ i, 0 < q.w i → f i ≤ b) (i : I) (hi : 0 < q.w i) : f i = b := by
  by_contra hn
  have hlt : q.mean f < q.mean (fun _ => b) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,mul_lt_mul_of_pos_left
      ((hb i hi).lt_of_ne hn) hi⟩
    rcases (q.nn j).eq_or_lt with hz | hj
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (hb j hj) hj.le
  exact hlt.ne (he.trans (q.mean_const b).symm)

variable [DecidableEq L]

include hp ha ht hM in
/-- The probability laws for the two tests are identical. In particular
a law cannot evade a failure of balance at the top by using lower terms. -/
theorem carries_face_iff (c : E → K) :
    Carries (act t c M) p ↔ Carries (act t (face t p a c) (blocks p M)) p := by
  constructor
  · rintro ⟨q,hq,hc⟩
    refine ⟨q,hq,fun x hx => ?_⟩
    have he : height p a x = target p a :=
      mean_tight (f := height p a) (mean_height (f := id) hq a)
        (fun _ hy => act_bound hp ha ht hM (hc _ hy)) x hx
    simpa only [act_face hp ha ht hM,he,ite_true] using hc x hx
  · rintro ⟨q,hq,hc⟩
    refine ⟨q,hq,fun x hx hz => hc x hx ?_⟩
    simp [act_face hp ha ht hM,hz]

/-- Every tied block is arbitrary. No condition that it factor through
the original coordinate systems is imposed. -/
def BlockBalance (t : Chart E A) (c : E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K, (∀ l, Block (p l) (M l)) → Carries (act t c M) p

def FlagBalance (t : Chart E A) (c : E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K, (∀ l, Adapted (p l) (M l)) → Carries (act t c M) p

include hp ha ht in
theorem flag_iff_block (c : E → K) :
    FlagBalance t c p ↔ BlockBalance t (face t p a c) p := by
  refine ⟨fun h N hN => ?_, fun h N hN =>
    (carries_face_iff hp ha ht hN c).mpr (h _ (fun l => (hN l).block))⟩
  have he : blocks p N = N := by
    funext l
    ext i j
    by_cases hz : N l i j = 0
    · simp [blocks,grade,hz]
    simp [blocks,grade,(hN l).2 i j hz]
  have had := fun l => (hN l).adapted
  rw [← he] -- replace the coordinate matrices on the face
  exact (carries_face_iff hp ha ht had c).mp (h N had)

variable {s : Chart F B} {r : ∀ l, Law (B l)} {q : Law E} {u : Law F}
    (hr : ∀ l j, 0 < (r l).w j)
    (hu : ∀ l, u.map (s.ix l) = r l) (hm : ∀ l, q.map (t.ix l) = p l)
    (htop : Top t p q a) (hs : Top s r u a)

omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
/-- The expected score adds because the input laws tensor. -/
theorem target_prod (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l)) (a : L → ℝ)
    (hp : ∀ l i, 0 < (p l).w i) (hr : ∀ l j, 0 < (r l).w j) :
    target (fun l => (p l).prod (r l)) a = target p a + target r a := by
  unfold target
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← Law.prod_split]
  congr 1
  funext x
  simp only [Law.prod,Real.log_mul (hp l _).ne' (hr l _).ne',mul_add]

include hp hr in
omit [DecidableEq L] [∀ l, DecidableEq (A l)] [Fintype E] [Fintype F] in
theorem height_prod (t : Chart E A) (s : Chart F B) (a : L → ℝ) (x : E × F) :
    height (fun l => (p l).prod (r l)) a (tuple (t.prod s) x) =
      height p a (tuple t x.1) + height r a (tuple s x.2) := by
  simp only [height,tuple,Chart.prod,Law.prod,
    Real.log_mul (hp _ _).ne' (hr _ _).ne',mul_add,sum_add_distrib]

include hp hr hm hu htop hs
omit [DecidableEq L] [∀ l, DecidableEq (A l)] in
theorem face_prod (c : E → K) (d : F → K) :
    face (t.prod s) (fun l => (p l).prod (r l)) a (fun x => c x.1 * d x.2) =
      fun x => face t p a c x.1 * face s r a d x.2 := by
  funext x
  have he := htop.bound hm x.1
  have hf := hs.bound hu x.2
  simp only [face,height_prod hp hr,target_prod p r a hp hr]
  split_ifs <;> simp <;> exfalso <;> apply_assumption <;> linarith

variable [∀ l, DecidableEq (B l)]

include ha in
/-- Exact reduction for grouped products with new ties, including coincidences
of entire level profiles. Balance in every adapted basis is equivalent to
balance of the product of the two faces under all tied-block changes. -/
theorem mixed_flag_iff (c : E → K) (d : F → K) :
    FlagBalance (t.prod s) (fun x => c x.1 * d x.2) (fun l => (p l).prod (r l)) ↔
    BlockBalance (t.prod s) (fun x => face t p a c x.1 * face s r a d x.2)
      (fun l => (p l).prod (r l)) := by
  have hb (x : E × F) : height (fun l => (p l).prod (r l)) a (tuple (t.prod s) x) ≤
      target (fun l => (p l).prod (r l)) a := by
    rw [height_prod hp hr, target_prod p r a hp hr]
    exact add_le_add (htop.bound hm _) (hs.bound hu _)
  rw [flag_iff_block (fun l i => mul_pos (hp l i.1) (hr l i.2)) ha hb,
      face_prod hp hr hu hm htop hs]

#print axioms Adapted.det_grade
#print axioms Adapted.block
#print axioms Top.bound
#print axioms act_face
#print axioms carries_face_iff
#print axioms flag_iff_block
#print axioms face_prod
#print axioms mixed_flag_iff
end
end SmithMixed
