import Batched

/-! Adaptive batches with variable work. We allow three-way branching and affine outputs. -/
noncomputable section
open Filter Topology
namespace Batches
variable {E F I : Type} {b r : ℕ}

inductive Alg (E : Type) : ℕ → Type where
  | leaf (out : Probe E) : Alg E 0
  | node {r n : ℕ} (ask : Fin n → Probe E)
      (next : (Fin n → Ordering) → Alg E r) : Alg E (r+1)

namespace Alg
def run : {r : ℕ} → Alg E r → Vec E → ℝ × ℕ
  | _, leaf out, x => (out x, 0)
  | _, @node _ _ n qs next, x =>
    let z := run (next (fun i => sign (qs i x))) x
    (z.1, n + z.2)

def pull (L : Vec F →ᵃ[ℝ] Vec E) : {r : ℕ} → Alg E r → Alg F r
  | _, leaf out => leaf (out.comp L)
  | _, node qs next => node (fun i => (qs i).comp L) (fun u => pull L (next u))

theorem pull_run (L : Vec F →ᵃ[ℝ] Vec E) (a : Alg E r) (y : Vec F) :
    (a.pull L).run y = a.run (L y) := by
  induction a with
  | leaf => rfl
  | node qs next ih =>
    simp only [pull, run, AffineMap.comp_apply, ih]

def width : Alg E (r+1) → ℕ
  | @node _ _ n _ _ => n

def ask : (a : Alg E (r+1)) → Fin a.width → Probe E
  | node qs _ => qs

def child : (a : Alg E (r+1)) → (Fin a.width → Ordering) → Alg E r
  | node _ next => next

theorem node_run (a : Alg E (r+1)) (x : Vec E) (z : Fin a.width → Ordering)
    (hz : ∀ i, sign (a.ask i x) = z i) :
    a.run x = (((a.child z).run x).1, a.width + ((a.child z).run x).2) := by
  rw [← funext hz]
  cases a
  rfl

def score (a : Alg E r) (M : ℝ) (x : Vec E) (d : ℝ) : ℝ :=
  (a.run x).2 + if (a.run x).1 = d then 0 else 2*M

theorem width_le (a : Alg E (r+1)) {M : ℝ} (hm : 0 ≤ M) (x : Vec E) (d : ℝ) :
    (a.width : ℝ) ≤ a.score M x d := by
  rw [score, node_run a x _ (fun _ => rfl), Nat.cast_add]
  split <;> linarith [Nat.cast_nonneg (α := ℝ)
    (((a.child (fun i => sign (a.ask i x))).run x).2)]

end Alg

def hit (a : Alg (Row b E) (r+1)) (σ : Choice b E) : Prop := ∃ i, bad (a.ask i) σ

open scoped Classical in
theorem plane_count [Fintype E] (q : Probe (Row b E)) :
    (4:ℝ)^b * (∑ σ : Choice b E, if bad q σ then (1:ℝ) else 0)
      ≤ Fintype.card (Choice b E) := by
  by_cases h : ∃ σ, bad q σ
  · obtain ⟨σ,hσ⟩ := h
    obtain ⟨e,f,ne,he,hf⟩ := active_pair hσ
    let T := { τ : Choice b E // bad q τ }
    let B := Fin b → Bool
    let j : (B × B) × T → Choice b E := fun x g =>
      if g = e then x.1.1 else if g = f then x.1.2 else x.2.val g
    have inj : Function.Injective j := by
      rintro ⟨⟨a,c⟩,s⟩ ⟨⟨u,v⟩,t⟩ eq
      have ea : a = u := by simpa [j] using congrFun eq e
      have ec : c = v := by simpa [j,ne.symm] using congrFun eq f
      have es : s = t := by
        apply Subtype.ext
        funext g
        by_cases eg : g = e
        · rw [eg]; exact bad_unique s.property t.property he
        by_cases fg : g = f
        · rw [fg]; exact bad_unique s.property t.property hf
        simpa [j,eg,fg] using congrFun eq g
      rw [ea,ec,es]
    have hc := Fintype.card_le_of_injective j inj
    have ht : (∑ τ : Choice b E, if bad q τ then (1:ℝ) else 0) = (Fintype.card T : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [T,Fintype.card_subtype]
    rw [ht]
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    have cb : Fintype.card B = 2^b := by simp [B]
    rw [cb, ← mul_pow] at hc
    exact_mod_cast hc
  · push Not at h
    simp [h]

open scoped Classical in
theorem hit_count [Fintype E] (a : Alg (Row b E) (r+1)) :
    (4:ℝ)^b * (∑ σ : Choice b E, if hit a σ then (1:ℝ) else 0) ≤
      (Fintype.card (Choice b E) : ℝ) * a.width := by
  calc
    _ ≤ (4:ℝ)^b * ∑ σ : Choice b E, ∑ i : Fin a.width, if bad (a.ask i) σ then (1:ℝ) else 0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro σ _
      split
      · next h =>
          obtain ⟨i,hi⟩ := h
          apply le_trans _ (Finset.single_le_sum (f := fun i =>
            if bad (a.ask i) σ then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num)
            (Finset.mem_univ i))
          simp [hi]
      · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ ∑ _i : Fin a.width, (Fintype.card (Choice b E) : ℝ) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => plane_count (a.ask i)
    _ = _ := by simp [mul_comm]

open scoped Classical in
theorem average [Fintype E] [Fintype I] (a : I → Alg (Row b E) (r+1))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ σ, (∑ i, p i * ((4:ℝ)^b * (if hit (a i) σ then 1 else 0))) ≤
      ∑ i, p i * (a i).width := by
  by_contra! h
  have gt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => h σ)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm, Finset.mul_sum,Finset.card_univ] at gt
  apply gt.not_ge
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm _ (p i)]
  exact mul_le_mul_of_nonneg_left (hit_count _) (hp i)

def Hard (r : ℕ) (M : ℝ) (f : Vec E → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → Alg E r) (p : I → ℝ), (∀ i, 0 ≤ p i) →
    ∀ P : Vec E → Prop, (∀ᶠ x in 𝓝 0, P x) →
      ∃ x, P x ∧ (∑ i, p i * M) ≤ ∑ i, p i * (a i).score M x (f x)

def base (x : Vec Bool) := min (x false) (x true)

def ray (t : ℝ) : Vec Bool := fun i => if i then 0 else t

theorem antipodal (a : Alg Bool 0) (t : ℝ) :
    (a.run (ray t)).1 + (a.run (ray (-t))).1 = 2 * (a.run 0).1 := by
  cases a with
  | leaf q =>
    have eq : ray (-t) = -ray t := by funext i; cases i <;> simp [ray]
    have add (u : Vec Bool) : q (u + 0) = q.linear u + q 0 := q.map_vadd 0 u
    have h := add (ray t)
    have k := add (ray (-t))
    simp only [eq, add_zero, map_neg] at k h
    simp only [Alg.run, eq]
    linarith

theorem hard_base (M : ℝ) (hm : 0 ≤ M) : Hard 0 M base := by
  intro I _ a p hp P h
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have c : Continuous ray := by
    apply continuous_pi
    intro i
    cases i
    · exact continuous_id
    · exact continuous_const
  have z : ray 0 = 0 := by funext i; simp [ray]
  have ok : ∀ᶠ t : ℝ in 𝓝 0, P (ray t) := (c.tendsto 0).eventually (by rwa [z])
  have ok' : ∀ᶠ t : ℝ in 𝓝 0, P (ray (-t)) :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by simpa using ok)
  have no : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, -t ≠ 2 * ((a i).run 0).1 := by
    apply eventually_all.mpr
    intro i
    by_cases hz : -(0:ℝ) = 2 * ((a i).run 0).1
    · exact pos.mono fun t ht => by rw [← hz]; linarith
    · exact (continuous_neg.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hn, h1, h2⟩ := (pos.and (no.and ((ok.and ok').filter_mono
    nhdsWithin_le_nhds))).exists
  have both : (∑ i, p i * M) + (∑ i, p i * M) ≤
      (∑ i, p i * (a i).score M (ray t) (base (ray t))) +
      (∑ i, p i * (a i).score M (ray (-t)) (base (ray (-t)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have sum := antipodal (a i) t
    have badt := hn i
    have n1 := Nat.cast_nonneg (α := ℝ) (((a i).run (ray t)).2)
    have n2 := Nat.cast_nonneg (α := ℝ) (((a i).run (ray (-t))).2)
    have b1 : base (ray t) = 0 := min_eq_right ht.le
    have b2 : base (ray (-t)) = -t := min_eq_left (neg_nonpos.mpr ht.le)
    rw [b1,b2,Alg.score,Alg.score]
    split <;> split <;> first | linarith | exact (badt (by linarith)).elim
  by_contra! hf
  linarith [hf _ h1, hf _ h2]

def Alg.offset (c : ℝ) : {r : ℕ} → Alg E r → Alg E r
  | _, leaf out => leaf (out - AffineMap.const ℝ _ c)
  | _, node qs next => node qs (fun z => offset c (next z))

theorem Alg.offset_run (c : ℝ) (a : Alg E r) (x : Vec E) :
    (a.offset c).run x = ((a.run x).1 - c, (a.run x).2) := by
  induction a with
  | leaf => rfl
  | node qs next ih => simp only [offset,run,ih]

theorem hard_step [Fintype E] {f : Vec E → ℝ} (hb : 0 < b)
    (t : ℝ → ℝ) (trans : ∀ y c, f (fun e => y e + c) = f y + t c)
    (ih : Hard r (4^b) f) : Hard (r+1) (4^b) (fun x : Vec (Row b E) => f (compress x)) := by
  classical
  intro I _ a p hp P h
  obtain ⟨σ,hσ⟩ := average a p hp
  let J := (i : I) × Fin (a i).width
  let q : J → Probe (Row b E) :=
    fun j => if hit (a j.1) σ then 0 else (a j.1).ask j.2
  have ok : ∀ j, ¬bad (q j) σ := by
    rintro ⟨i,u⟩
    by_cases hi : hit (a i) σ
    · simp [q, hi, bad]
    · simpa only [q, ite_eq_right hi] using (show ¬bad ((a i).ask u) σ from fun hx => hi ⟨u,hx⟩)
  obtain ⟨L,ans,c,inv,near⟩ := freeze hb q ok h
  let a' : I → Alg E r := fun i => (((a i).child (fun j => ans ⟨i,j⟩)).pull L).offset (t c)
  let p' : I → ℝ := fun i => if hit (a i) σ then 0 else p i
  have hp' : ∀ i, 0 ≤ p' i := by
    intro i
    unfold p'
    split
    · exact le_rfl
    · exact hp i
  obtain ⟨y,⟨py,hy⟩,score⟩ := ih I a' p' hp' _ near
  refine ⟨L y,py,?_⟩
  simp only [inv,trans]
  have budget : (∑ i, p i * (4:ℝ)^b) ≤ (∑ i, p i * (a i).width) + ∑ i, p' i * 4^b := by
    apply le_trans _ (add_le_add_left hσ _)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : hit (a i) σ <;> simp [p',hi]
  apply le_trans (budget.trans (add_le_add_right score _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : hit (a i) σ
  · simpa [p',hi] using mul_le_mul_of_nonneg_left
      ((a i).width_le (M := 4^b) (by positivity) (L y) (f y + t c)) (hp i)
  · have eq : ∀ j, sign ((a i).ask j (L y)) = ans ⟨i,j⟩ :=
      fun j => by simpa [q,hi] using hy ⟨i,j⟩
    simp only [p', ite_eq_right hi, a', Alg.score, Alg.offset_run, sub_eq_iff_eq_add, Alg.pull_run, Alg.node_run (a i) (L y) _ eq,
      Nat.cast_add]
    exact le_of_eq (by ring)

def Vars (b : ℕ) : ℕ → Type
  | 0 => Bool
  | r+1 => Row b (Vars b r)

instance vf (b : ℕ) : (r : ℕ) → Fintype (Vars b r)
  | 0 => inferInstanceAs (Fintype Bool)
  | r+1 => by
    letI := vf b r
    exact inferInstanceAs (Fintype (Row b (Vars b r)))

def dist (b : ℕ) : (r : ℕ) → Vec (Vars b r) → ℝ
  | 0 => base
  | r+1 => fun x => dist b r (compress (E := Vars b r) (b := b) x)

theorem var_count (b r : ℕ) : Fintype.card (Vars b r) = 2 * (2*b)^r := by
  induction r with
  | zero => change Fintype.card Bool = _; simp
  | succ r ih =>
    change Fintype.card (Vars b r × Fin b × Bool) = _
    rw [Fintype.card_prod, Fintype.card_prod, ih, Fintype.card_bool, Fintype.card_fin, pow_succ]
    ring

theorem dist_const (b r : ℕ) (x : Vec (Vars b r)) (c : ℝ) :
    dist b r (fun e => x e + c) = dist b r x + b^r * c := by
  induction r generalizing c with
  | zero =>
    change base (fun e => x e + c) = base x + (b:ℝ)^0 * c
    simp [base,min_add_add_right]
  | succ r ih =>
    let z : Vec (Row b (Vars b r)) := x
    have hc : compress (fun e => z e + c) = fun e => compress z e + (b:ℝ) * c := by
      funext e
      simp [compress,min_add_add_right,Finset.sum_add_distrib]
    change dist b r (compress (fun e => z e + c)) =
      dist b r (compress z) + (b:ℝ)^(r+1)*c
    rw [hc, ih, pow_succ]
    ring

/-- On one common input near zero, expected comparison count plus 2*4^b
times error probability is at least 4^b. Weights need not be normalized. -/
theorem round_bound (hb : 0 < b) (r : ℕ) : Hard r (4^b) (dist b r) := by
  induction r with
  | zero => exact hard_base _ (by positivity)
  | succ r ih => exact hard_step hb (fun c => (b:ℝ)^r*c) (dist_const b r) ih

theorem deterministic (hb : 0 < b) (a : Alg (Vars b r) r)
    (correct : ∀ᶠ x in 𝓝 0, (a.run x).1 = dist b r x) :
    ∀ P : Vec (Vars b r) → Prop, (∀ᶠ x in 𝓝 0, P x) →
      ∃ x, P x ∧ 4^b ≤ (a.run x).2 := by
  intro P h
  obtain ⟨x, ⟨hx,ex⟩,le⟩ := round_bound hb r Unit (fun _ => a) (fun _ => 1)
    (fun _ => zero_le_one) _ (h.and correct)
  refine ⟨x,hx,?_⟩
  simp [Alg.score,ex] at le
  exact_mod_cast le

#print axioms Alg.pull_run
#print axioms plane_count
#print axioms dist_const
#print axioms average
#print axioms hard_base
#print axioms hard_step
#print axioms var_count
#print axioms round_bound
#print axioms deterministic

end Batches
