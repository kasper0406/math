import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-support laws for the finite-place price. No constraints on the number of
legs or their dimensions, no strict positivity assumption on marginal laws.
Coefficients are real log costs (including the parameter). A support index may
be omitted or repeated, so it can also index individual passive coefficients.
-/
namespace Price
open Finset Real
noncomputable section

variable {E F I J : Type} [Fintype E] [Fintype F] [Fintype I] [Fintype J]

structure Law (E : Type) [Fintype E] where
  w : E → ℝ
  nn : ∀ e, 0 ≤ w e
  total : ∑ e, w e = 1

namespace Law

def mean (q : Law E) (g : E → ℝ) := ∑ e, q.w e * g e

theorem mean_add (q : Law E) (f g : E → ℝ) :
    q.mean (fun e => f e + g e) = q.mean f + q.mean g := by
  simp [mean, mul_add, sum_add_distrib]

theorem mean_const (q : Law E) (x : ℝ) : q.mean (fun _ => x) = x := by
  simp [mean, ← sum_mul, q.total]

theorem mean_mono (q : Law E) {f g : E → ℝ} (h : ∀ e, 0 < q.w e → f e ≤ g e) :
    q.mean f ≤ q.mean g := by
  refine sum_le_sum fun e _ => ?_
  rcases (q.nn e).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h e hp) hp.le

open scoped Classical in
def map (q : Law E) (f : E → I) : Law I where
  w i := ∑ e, if f e = i then q.w e else 0
  nn i := sum_nonneg fun e _ => by split <;> simp [q.nn]
  total := by rw [sum_comm]; simp [q.total]

theorem mean_map (q : Law E) (f : E → I) (g : I → ℝ) :
    (q.map f).mean g = q.mean (fun e => g (f e)) := by
  classical
  unfold mean map
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  simp only [ite_mul, zero_mul]
  exact Fintype.sum_ite_eq (f e) (fun j => q.w e * g j)

theorem ext_mean (q r : Law E) (h : ∀ g, q.mean g = r.mean g) : q = r := by
  classical
  have hw : q.w = r.w := by
    funext j
    simpa [mean, mul_ite] using h (fun i => if i = j then 1 else 0)
  cases q; cases r; congr

theorem map_map (q : Law E) (f : E → I) (g : I → J) :
    (q.map f).map g = q.map (fun e => g (f e)) := by
  apply ext_mean; intro h; simp only [mean_map]

theorem map_pos (q : Law E) (f : E → I) {e : E} (he : 0 < q.w e) :
    0 < (q.map f).w (f e) := by
  classical
  unfold map
  refine lt_of_lt_of_le he ?_
  have h := single_le_sum (f := fun z => if f z = f e then q.w z else 0)
    (fun z _ => by dsimp; split <;> simp [q.nn]) (mem_univ e)
  simpa using h

def prod (q : Law E) (r : Law F) : Law (E × F) where
  w x := q.w x.1 * r.w x.2
  nn _ := mul_nonneg (q.nn _) (r.nn _)
  total := by rw [Fintype.sum_prod_type, ← sum_mul_sum, q.total, r.total, one_mul]

theorem prod_mean (q : Law E) (r : Law F) (f : E × F → ℝ) :
    (q.prod r).mean f = q.mean (fun e => r.mean (fun y => f (e,y))) := by
  unfold mean prod
  rw [Fintype.sum_prod_type]
  simp only [mul_sum, mul_assoc]

theorem map_prod (q : Law E) (r : Law F) (f : E → I) (g : F → J) :
    (q.prod r).map (fun x => (f x.1,g x.2)) = (q.map f).prod (r.map g) := by
  apply ext_mean; intro h; simp only [mean_map, prod_mean]

theorem mean_split (q : Law (E × F)) (f : E → ℝ) (g : F → ℝ) :
    q.mean (fun x => f x.1 + g x.2) = (q.map Prod.fst).mean f + (q.map Prod.snd).mean g := by
  rw [mean_map, mean_map, ← mean_add]

theorem prod_split (q : Law E) (r : Law F) (f : E → ℝ) (g : F → ℝ) :
    (q.prod r).mean (fun x => f x.1 + g x.2) = q.mean f + r.mean g := by
  rw [prod_mean]
  simp_rw [mean_add, mean_const]

def H (q : Law E) := q.mean (fun e => -log (q.w e))

theorem gibbs (q r : Law E) (h : ∀ e, 0 < q.w e → 0 < r.w e) :
    q.H ≤ q.mean (fun e => -log (r.w e)) := by
  have haux : ∀ e, q.w e * -log (q.w e) ≤ q.w e * -log (r.w e) + (r.w e - q.w e) := by
    intro e
    rcases (q.nn e).eq_or_lt with hz | hp
    · simp [← hz, r.nn]
    · have hs := log_le_sub_one_of_pos (div_pos (h e hp) hp)
      rw [log_div (h e hp).ne' hp.ne'] at hs
      have hh := mul_le_mul_of_nonneg_right hs hp.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
      linarith
  have H := sum_le_sum (s := univ) (fun e _ => haux e)
  rw [sum_add_distrib, sum_sub_distrib, r.total, q.total, sub_self, add_zero] at H
  exact H

theorem subadd (q : Law (E × F)) :
    q.H ≤ (q.map Prod.fst).H + (q.map Prod.snd).H := by
  refine (gibbs q ((q.map Prod.fst).prod (q.map Prod.snd))
    (fun e he => mul_pos (q.map_pos _ he) (q.map_pos _ he))).trans ?_
  unfold H
  rw [← mean_split]
  refine q.mean_mono fun e he => ?_
  simp only [prod, log_mul (q.map_pos Prod.fst he).ne' (q.map_pos Prod.snd he).ne', neg_add, le_refl]

theorem prod_H (q : Law E) (r : Law F) : (q.prod r).H = q.H + r.H := by
  unfold H
  rw [← prod_split]
  have h : ∀ e, 0 < (q.prod r).w e → -log ((q.prod r).w e) = -log (q.w e.1) + -log (r.w e.2) := by
    intro e he
    have hn : q.w e.1 * r.w e.2 ≠ 0 := he.ne'
    rw [mul_ne_zero_iff] at hn
    simp only [prod, log_mul hn.1 hn.2, neg_add]
  exact le_antisymm ((q.prod r).mean_mono (fun e he => (h e he).le))
    ((q.prod r).mean_mono (fun e he => (h e he).ge))

end Law

variable {L : Type} [Fintype L] {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]

/-- A fixed basis with finite nonzero support E. -/
structure Chart (E : Type) (A : L → Type) where
  ix : ∀ l, E → A l
  c : E → ℝ

namespace Chart

def score (t : Chart E A) (a : L → ℝ) (q : Law E) :=
  q.mean t.c + ∑ l, a l * (q.map (t.ix l)).H

def prod (t : Chart E A) (s : Chart F B) : Chart (E × F) (fun l => A l × B l) where
  ix l x := (t.ix l x.1, s.ix l x.2)
  c x := t.c x.1 + s.c x.2

theorem score_prod (t : Chart E A) (s : Chart F B) (a : L → ℝ) (q : Law E) (r : Law F) :
    (t.prod s).score a (q.prod r) = t.score a q + s.score a r := by
  simp only [score, prod, Law.prod_split, Law.map_prod, Law.prod_H, mul_add, sum_add_distrib]
  ring

theorem score_le (t : Chart E A) (s : Chart F B) (a : L → ℝ) (ha : ∀ l, 0 ≤ a l)
    (u : Law (E × F)) :
    (t.prod s).score a u ≤ t.score a (u.map Prod.fst) + s.score a (u.map Prod.snd) := by
  unfold score prod
  rw [Law.mean_split, add_add_add_comm ((u.map Prod.fst).mean t.c) (∑ l, _)]
  apply add_le_add le_rfl
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ha l)
  have h := (u.map (fun x => (t.ix l x.1, s.ix l x.2))).subadd
  simpa only [Law.map_map] using h

/-- Exact optimum with a witness, without an assumption about uniqueness. -/
def MaxAt (t : Chart E A) (a : L → ℝ) (v : ℝ) : Prop :=
  (∀ q : Law E, t.score a q ≤ v) ∧ ∃ q : Law E, t.score a q = v

theorem max_prod {t : Chart E A} {s : Chart F B} {a : L → ℝ} (ha : ∀ l, 0 ≤ a l)
    {v w : ℝ} (ht : t.MaxAt a v) (hs : s.MaxAt a w) :
    (t.prod s).MaxAt a (v+w) := by
  refine ⟨fun u => (t.score_le s a ha u).trans (add_le_add (ht.1 _) (hs.1 _)), ?_⟩
  obtain ⟨q,hq⟩ := ht.2
  obtain ⟨r,hr⟩ := hs.2
  exact ⟨q.prod r, (score_prod t s a q r).trans (congrArg₂ (· + ·) hq hr)⟩

end Chart

namespace Chart
/-- Gibbs-adjusted coefficient. For p proportional to exp(-x/a), its maximum
is the finite-support dual objective, with the log partition functions included. -/
def adjusted (t : Chart E A) (a : L → ℝ) (p : ∀ l, Law (A l)) (e : E) :=
  t.c e + ∑ l, a l * -log ((p l).w (t.ix l e))

theorem adjusted_mean (t : Chart E A) (a : L → ℝ) (q : Law E) (p : ∀ l, Law (A l)) :
    q.mean (t.adjusted a p) =
      q.mean t.c + ∑ l, a l * (q.map (t.ix l)).mean (fun j => -log ((p l).w j)) := by
  unfold adjusted
  rw [Law.mean_add]
  simp only [Law.mean_map]
  simp only [Law.mean, mul_sum]
  rw [sum_comm (f := fun e l => q.w e * (a l * -log ((p l).w (t.ix l e))))]
  simp only [mul_left_comm]

theorem upper_of_adjusted (t : Chart E A) {a : L → ℝ} (ha : ∀ l, 0 ≤ a l)
    {p : ∀ l, Law (A l)} (hp : ∀ l j, 0 < (p l).w j)
    {v : ℝ} (hc : ∀ e, t.adjusted a p e ≤ v) (q : Law E) : t.score a q ≤ v := by
  calc
    _ ≤ q.mean (t.adjusted a p) := by
      rw [adjusted_mean]
      refine add_le_add le_rfl (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ha l))
      exact Law.gibbs _ _ (fun j _ => hp l j)
    _ ≤ q.mean (fun _ => v) := q.mean_mono (fun e _ => hc e)
    _ = _ := q.mean_const _

/-- All charged entries meet the threshold. When it is an upper bound on
the adjusted coefficients, the law is supported on the maximizing face. -/
def Balanced (t : Chart E A) (a : L → ℝ) (p : ∀ l, Law (A l)) (v : ℝ) : Prop :=
  ∃ q : Law E, (∀ l, q.map (t.ix l) = p l) ∧ ∀ e, 0 < q.w e → v ≤ t.adjusted a p e

theorem lower_of_balanced {t : Chart E A} {a : L → ℝ} {p : ∀ l, Law (A l)} {v : ℝ}
    (h : t.Balanced a p v) : ∃ q, v ≤ t.score a q := by
  obtain ⟨q,hq,hc⟩ := h
  refine ⟨q, ?_⟩
  calc
    v = q.mean (fun _ => v) := (q.mean_const _).symm
    _ ≤ q.mean (t.adjusted a p) := q.mean_mono hc
    _ = _ := by simp only [adjusted_mean, score, Law.H, hq]

theorem max_of_balanced {t : Chart E A} {a : L → ℝ} (ha : ∀ l, 0 ≤ a l)
    {p : ∀ l, Law (A l)} (hp : ∀ l j, 0 < (p l).w j)
    {v : ℝ} (hc : ∀ e, t.adjusted a p e ≤ v) (h : t.Balanced a p v) :
    t.MaxAt a v := by
  have H := t.upper_of_adjusted ha hp hc
  obtain ⟨q,hq⟩ := lower_of_balanced h
  exact ⟨H, q, (H q).antisymm hq⟩

theorem balanced_prod {t : Chart E A} {s : Chart F B} {a : L → ℝ}
    {p : ∀ l, Law (A l)} {r : ∀ l, Law (B l)} {v w : ℝ}
    (ht : t.Balanced a p v) (hs : s.Balanced a r w) :
    (t.prod s).Balanced a (fun l => (p l).prod (r l)) (v+w) := by
  obtain ⟨q,hq,hc⟩ := ht
  obtain ⟨u,hu,hd⟩ := hs
  refine ⟨q.prod u, fun l => ?_, fun x hx => ?_⟩
  · simp only [prod, Law.map_prod, hq, hu]
  · have h1 : 0 < q.w x.1 := pos_of_mul_pos_left hx (u.nn x.2)
    have h2 : 0 < u.w x.2 := pos_of_mul_pos_right hx (q.nn x.1)
    refine (add_le_add (hc _ h1) (hd _ h2)).trans_eq ?_
    have hlog : ∀ l, log ((p l).w (t.ix l x.1) * (r l).w (s.ix l x.2)) =
        log ((p l).w (t.ix l x.1)) + log ((r l).w (s.ix l x.2)) := by
      intro l
      rw [← hq, ← hu]
      exact log_mul (q.map_pos _ h1).ne' (u.map_pos _ h2).ne'
    simp only [adjusted, prod, Law.prod, hlog, neg_add, mul_add, sum_add_distrib]
    ring
end Chart

/-- `C E t` means that `t` occurs in the allowed basis family, with support
indexed by E. The family may include charts with different finite supports. -/
abbrev Family (A : L → Type) := ∀ E : Type, Chart E A → Prop

/-- Infimum over charts of the supremum of entropy scores. Neither extremum
is assumed to be attained. -/
def IsPrice (C : Family A) (a : L → ℝ) (v : ℝ) : Prop :=
  (∀ (E : Type) [Fintype E] (t : Chart E A), C E t →
    ∀ x : ℝ, (∀ q : Law E, t.score a q ≤ x) → v ≤ x) ∧
  (∀ ε : ℝ, 0 < ε → ∃ (E : Type) (_ : Fintype E) (t : Chart E A),
    C E t ∧ ∀ q : Law E, t.score a q ≤ v + ε)

def IncludesProducts (C : Family A) (D : Family B) (G : Family (fun l => A l × B l)) : Prop :=
  ∀ (E F : Type) [Fintype E] [Fintype F] (t : Chart E A) (s : Chart F B),
    C E t → D F s → G (E × F) (t.prod s)

variable {C : Family A} {D : Family B} {G : Family (fun l => A l × B l)}
    {a : L → ℝ} {v w : ℝ}

theorem upper_approx (ha : ∀ l, 0 ≤ a l) (hc : IsPrice C a v) (hd : IsPrice D a w)
    (hi : IncludesProducts C D G) (ε : ℝ) (he : 0 < ε) :
    ∃ (T : Type) (_ : Fintype T) (z : Chart T (fun l => A l × B l)),
      G T z ∧ ∀ q : Law T, z.score a q ≤ v + w + ε := by
  obtain ⟨E,_,t,hct,ht⟩ := hc.2 (ε/2) (half_pos he)
  obtain ⟨F,_,s,hds,hs⟩ := hd.2 (ε/2) (half_pos he)
  refine ⟨E × F, inferInstance, t.prod s, hi E F t s hct hds, fun q => ?_⟩
  exact (t.score_le s a ha q).trans ((add_le_add (ht _) (hs _)).trans_eq (by ring))

/-- The upper inequality also holds when the grouped family has extra charts. -/
theorem product_le (ha : ∀ l, 0 ≤ a l) (hc : IsPrice C a v) (hd : IsPrice D a w)
    (hi : IncludesProducts C D G) {z : ℝ} (hg : IsPrice G a z) : z ≤ v+w := by
  by_contra! h
  obtain ⟨T,_,t,hg',ht⟩ := upper_approx ha hc hd hi ((z - (v+w))/2) (by linarith)
  have := hg.1 T t hg' _ ht
  linarith

/-- A sufficient certificate for the lower bound in all grouped bases. -/
theorem product_of_balanced (ha : ∀ l, 0 ≤ a l) (hc : IsPrice C a v) (hd : IsPrice D a w)
    (hi : IncludesProducts C D G)
    (hb : ∀ (T : Type) [Fintype T] (t : Chart T (fun l => A l × B l)),
      G T t → ∃ p, t.Balanced a p (v+w)) :
    IsPrice G a (v+w) := by
  refine ⟨fun T _ t ht x hx => ?_, upper_approx ha hc hd hi⟩
  obtain ⟨p,hp⟩ := hb T t ht
  obtain ⟨q,hq⟩ := Chart.lower_of_balanced hp
  exact hq.trans (hx q)

namespace Chart

variable [∀ l, Nonempty (A l)]

/-- Potentials are in units of log price. The parameter is absorbed in x. -/
def Z (a : L → ℝ) (x : ∀ l, A l → ℝ) (l : L) :=
  ∑ j, exp (-x l j / a l)

omit [Fintype L] in
theorem Z_pos (a : L → ℝ) (x : ∀ l, A l → ℝ) (l : L) : 0 < Z a x l :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def soft (a : L → ℝ) (x : ∀ l, A l → ℝ) (l : L) : Law (A l) where
  w j := exp (-x l j / a l) / Z a x l
  nn _ := (div_pos (exp_pos _) (Z_pos _ _ _)).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (Z_pos a x l).ne'

def height (t : Chart E A) (x : ∀ l, A l → ℝ) (e : E) :=
  t.c e + ∑ l, x l (t.ix l e)

def penalty (a : L → ℝ) (x : ∀ l, A l → ℝ) :=
  ∑ l, a l * log (Z a x l)

omit [Fintype E] in
theorem adjusted_soft (t : Chart E A) (ha : ∀ l, 0 < a l) (x : ∀ l, A l → ℝ) (e : E) :
    t.adjusted a (soft a x) e = t.height x e + penalty a x := by
  unfold adjusted height penalty
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [soft, log_div (exp_pos _).ne' (Z_pos _ _ _).ne', log_exp]
  rw [neg_sub, mul_sub, mul_div_cancel₀ _ (ha l).ne']
  ring

theorem weak_dual (t : Chart E A) (ha : ∀ l, 0 < a l)
    (x : ∀ l, A l → ℝ) (b : ℝ) (h : ∀ e, t.height x e ≤ b) (q : Law E) :
    t.score a q ≤ b + penalty a x := by
  refine t.upper_of_adjusted (fun l => (ha l).le) (p := soft a x)
    (fun l j => div_pos (exp_pos _) (Z_pos _ _ _)) (fun e => ?_) q
  rw [adjusted_soft t ha]
  exact add_le_add (h e) le_rfl

/-- A support law on the maximizing face with the soft marginals. -/
def Active (t : Chart E A) (a : L → ℝ) (x : ∀ l, A l → ℝ) (b : ℝ) : Prop :=
  (∀ e, t.height x e ≤ b) ∧ ∃ q : Law E, (∀ l, q.map (t.ix l) = soft a x l) ∧
    ∀ e, 0 < q.w e → t.height x e = b

theorem exact_of_active {t : Chart E A} (ha : ∀ l, 0 < a l)
    {x : ∀ l, A l → ℝ} {b : ℝ} (h : t.Active a x b) : t.MaxAt a (b + penalty a x) := by
  obtain ⟨hb,q,hq,hc⟩ := h
  refine max_of_balanced (fun l => (ha l).le) (p := soft a x)
    (fun l j => div_pos (exp_pos _) (Z_pos _ _ _)) (fun e => ?_) ⟨q,hq,fun e he => ?_⟩
  · rw [adjusted_soft t ha]
    exact add_le_add (hb e) le_rfl
  · rw [adjusted_soft t ha, hc e he]

/-- Balance on the active face suffices for global optimality over every
choice of potentials in this chart. -/
theorem dual_min {t : Chart E A} (ha : ∀ l, 0 < a l)
    {x : ∀ l, A l → ℝ} {b : ℝ} (h : t.Active a x b)
    (y : ∀ l, A l → ℝ) (d : ℝ) (hd : ∀ e, t.height y e ≤ d) :
    b + penalty a x ≤ d + penalty a y := by
  obtain ⟨q,hq⟩ := (exact_of_active ha h).2
  exact hq.symm.trans_le (weak_dual t ha y d hd q)

variable [∀ l, Nonempty (B l)]

def addPotential (x : ∀ l, A l → ℝ) (y : ∀ l, B l → ℝ)
    (l : L) (j : A l × B l) := x l j.1 + y l j.2

omit [Fintype L] [∀ l, Nonempty (A l)] [∀ l, Nonempty (B l)] in
theorem Z_prod (a : L → ℝ) (x : ∀ l, A l → ℝ) (y : ∀ l, B l → ℝ) (l : L) :
    Z a (addPotential x y) l = Z a x l * Z a y l := by
  simp only [Z, addPotential, Fintype.sum_prod_type, neg_add, add_div, exp_add, sum_mul_sum]

omit [Fintype L] in
theorem soft_prod (a : L → ℝ) (x : ∀ l, A l → ℝ) (y : ∀ l, B l → ℝ) (l : L) :
    soft a (addPotential x y) l = (soft a x l).prod (soft a y l) := by
  apply Law.ext_mean
  intro g
  unfold Law.mean
  refine sum_congr rfl fun j _ => ?_
  simp only [soft, Z_prod, addPotential, neg_add, add_div, exp_add, Law.prod, div_mul_div_comm]

theorem penalty_prod (a : L → ℝ) (x : ∀ l, A l → ℝ) (y : ∀ l, B l → ℝ) :
    penalty a (addPotential x y) = penalty a x + penalty a y := by
  simp only [penalty, Z_prod, log_mul (Z_pos _ _ _).ne' (Z_pos _ _ _).ne', mul_add,
    sum_add_distrib]

theorem active_prod {t : Chart E A} {s : Chart F B} {x : ∀ l, A l → ℝ}
    {y : ∀ l, B l → ℝ} {b d : ℝ} (ht : t.Active a x b) (hs : s.Active a y d) :
    (t.prod s).Active a (addPotential x y) (b+d) := by
  obtain ⟨hb,q,hq,hc⟩ := ht
  obtain ⟨hd,u,hu,hf⟩ := hs
  have he : ∀ e, (t.prod s).height (addPotential x y) e =
      t.height x e.1 + s.height y e.2 := by
    intro e
    simp only [height, prod, addPotential, sum_add_distrib]
    ring
  refine ⟨fun e => (he e).trans_le (add_le_add (hb _) (hd _)), q.prod u, fun l => ?_,
    fun e hp => ?_⟩
  · simp only [prod, Law.map_prod, hq, hu, soft_prod]
  · rw [he, hc _ (pos_of_mul_pos_left hp (u.nn e.2)), hf _ (pos_of_mul_pos_right hp (q.nn e.1))]

/-- The competing potential z on each paired coordinate need not split as
a sum of potentials, although the support chart must be a product. -/
theorem product_dual_min {t : Chart E A} {s : Chart F B} (ha : ∀ l, 0 < a l)
    {x : ∀ l, A l → ℝ} {y : ∀ l, B l → ℝ} {b d : ℝ}
    (ht : t.Active a x b) (hs : s.Active a y d)
    (z : ∀ l, A l × B l → ℝ) (k : ℝ) (hz : ∀ e, (t.prod s).height z e ≤ k) :
    (b + penalty a x) + (d + penalty a y) ≤ k + penalty a z := by
  have h := dual_min ha (active_prod ht hs) z k hz
  rw [penalty_prod, add_add_add_comm] at h
  exact h

end Chart

#print axioms Chart.dual_min
#print axioms Chart.active_prod
#print axioms Chart.product_dual_min

#print axioms Chart.max_prod
#print axioms Chart.max_of_balanced
#print axioms Chart.balanced_prod
#print axioms product_le
#print axioms product_of_balanced

end
end Price
