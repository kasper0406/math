import QueueTransfer
/-! An explicit input family defeating all short ternary comparison transcripts.
No restriction on integer control work between comparisons. -/
namespace QueueChain
open Finset
open scoped Classical
noncomputable section

def quota (t : ℕ) := 2^t
def scale (h : ℕ) := 16 * 2^(8*h)
def base (h t : ℕ) := 2^(8*h) * quota t
def rows (h t : ℕ) := 16 * base h t
def budget (h t : ℕ) := base h t * h * h / 32
def exceptions (h t : ℕ) := 2 * base h t * h

theorem factor (h t : ℕ) : rows h t = scale h * quota t := by
  unfold rows scale base; ring

theorem service_limit (h t : ℕ) :
    16*budget h t + rows h t*(h*(h/16)) + h*h*(h*quota t) ≤ h*exceptions h t := by
  by_cases hh : h = 0
  · subst h; simp [budget]
  have sm : 2*(h*quota t) ≤ base h t := by
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ 2 * 2^h := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(h+1) := (pow_succ' _ _).symm
      _ ≤ 2^(8*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have sw : 32 * budget h t ≤ base h t*h*h := Nat.mul_div_le _ _
  unfold exceptions rows
  have div := Nat.mul_le_mul_left (base h t*h) (Nat.mul_div_le h 16)
  nlinarith only [div,sw,Nat.mul_le_mul_left (h*h) sm]

theorem many (a : ℕ) : (2^a)^(2^a) ≤ (2^a).factorial * 4^(2^a) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    let k := 2^a
    have le : k.factorial * k^k ≤ (k+k).factorial :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)).trans
        Nat.factorial_mul_pow_le_factorial
    rw [pow_succ]
    change (k*2)^(k*2) ≤ (k*2).factorial*4^(k*2)
    rw [mul_pow,pow_mul,show (2:ℕ)^(k*2) = 4^k by rw [Nat.mul_comm k 2,pow_mul]; norm_num]
    calc
      _ = k^k * k^k * 4^k := by rw [pow_two]
      _ ≤ k^k * (k.factorial*4^k)*4^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = (k.factorial*k^k)*4^(k+k) := by rw [pow_add]; ring
      _ ≤ (k*2).factorial*4^(k*2) := by rw [mul_two]; exact Nat.mul_le_mul_right _ le

def limit (h t : ℕ) :=
  2^(rows h t*h) * ((scale h)^(exceptions h t) * (quota t)^(rows h t*h))

theorem enough (h t : ℕ) (hh : 0 < h) :
    4 * (3^(budget h t) * limit h t) ≤ (rows h t).factorial ^ h := by
  have scale_eq : scale h = 2^(8*h+4) := by rw [pow_add]; unfold scale; ring
  have row_eq : rows h t = 2^(8*h+4+t) := by rw [factor, scale_eq,quota,pow_add (2:ℕ) (8*h+4) t]
  have low := Nat.pow_le_pow_left (many (8*h+4+t)) h
  rw [← row_eq,mul_pow,← pow_mul,← pow_mul] at low
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(rows h t*h) by positivity)
  apply le_trans _ low
  have inc := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (budget h t)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_right (limit h t) inc))).trans
  unfold limit
  have rhs : (rows h t)^(rows h t*h) = (2^(8*h+4+t))^(rows h t*h) :=
    congrArg (· ^ (rows h t*h)) row_eq
  rw [rhs,scale_eq,quota,show 4 = 2^2 by decide]
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have sw : 32 * budget h t ≤ base h t*h*h := Nat.mul_div_le _ _
  unfold rows exceptions
  have pos : 0 < base h t := by unfold base quota; positivity
  nlinarith only [sw,Nat.mul_pos pos hh, Nat.mul_pos (Nat.mul_pos pos hh) hh]

abbrev Inputs (h t : ℕ) := Family (rows h t) h
abbrev Scripts (h t : ℕ) := Finset (Plan (rows h t))

def fast {h t : ℕ} (a : Scripts h t) (π : Inputs h t) :=
  ∃ xs ∈ a, success π (quota t) (budget h t) xs

theorem few {h t : ℕ} (hh : 0 < h) (a : Scripts h t) (cap : a.card ≤ 3^(budget h t)) :
    4 * (univ.filter (fast (h := h) (t := t) a)).card ≤ Fintype.card (Inputs h t) := by
  let f (xs : Plan (rows h t)) :=
    (univ : Finset (Inputs h t)).filter (fun π => success π (quota t) (budget h t) xs)
  have covers : univ.filter (fast (h := h) (t := t) a) ⊆ a.biUnion f := by
    intro π hπ
    obtain ⟨xs,mem,ok⟩ := (mem_filter.mp hπ).2
    exact mem_biUnion.mpr ⟨xs,mem,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  have bound (xs) : (f xs).card ≤ limit h t :=
    one_plan xs (K := quota t) (factor h t) (by unfold scale; positivity)
      hh (service_limit h t) (f xs) (fun _ hx => (mem_filter.mp hx).2)
  have total : (a.biUnion f).card ≤ 3^(budget h t) * limit h t := by
    apply card_biUnion_le.trans
    have le := sum_le_sum (s := a) (fun xs _ => bound xs)
    rw [sum_const,nsmul_eq_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ cap)
  have size : Fintype.card (Inputs h t) = (rows h t).factorial^h := by
    simp [Inputs,Family,Order,Fintype.card_perm]
  rw [size]
  exact (Nat.mul_le_mul_left _ ((card_le_card covers).trans total)).trans (enough h t hh)

/-- Each deterministic seed can use any list of up to 3^budget scan scripts.
A common input defeats at least three quarters of an arbitrary finite multiset. -/
theorem hard_input (h t : ℕ) (hh : 0 < h) (n : ℕ) (plans : Fin n → Scripts h t)
    (cap : ∀ i, (plans i).card ≤ 3^(budget h t)) :
    ∃ π : Inputs h t, 4 * (univ.filter (fun i => fast (h := h) (t := t) (plans i) π)).card ≤ n := by
  suffices ∃ π ∈ (univ : Finset (Inputs h t)),
      4 * (univ.filter (fun i => fast (h := h) (t := t) (plans i) π)).card ≤ n by
    obtain ⟨π,_,hπ⟩ := this
    exact ⟨π,hπ⟩
  apply exists_le_of_sum_le univ_nonempty
  have eq (π : Inputs h t) :
      (univ.filter (fun i => fast (h := h) (t := t) (plans i) π)).card =
        ∑ i, if fast (h := h) (t := t) (plans i) π then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp_rw [eq]
  rw [← mul_sum,sum_comm,mul_sum]
  have z := sum_le_sum (s := univ) (fun i _ => few (t := t) hh (plans i) (cap i))
  simpa only [sum_boole,Nat.cast_id,sum_const_nat (fun _ _ => rfl),card_univ,
    Fintype.card_fin,Nat.mul_comm _ n] using z

#print axioms service_limit
#print axioms many
#print axioms enough
#print axioms few
#print axioms hard_input
end
end QueueChain

namespace QueueChain
open Finset
open scoped Classical

/-- The scan word may be chosen by an arbitrary ternary tree. -/
inductive Tree (r : ℕ) where
  | leaf (xs : Script r)
  | ask (lo eq hi : Tree r)

def traces {r : ℕ} (depth : ℕ) (tree : Tree r) : Finset (Script r) :=
  match tree, depth with
  | .leaf xs,_ => {xs}
  | .ask _ _ _,0 => ∅
  | .ask a b c,t+1 => traces t a ∪ traces t b ∪ traces t c

theorem size {r : ℕ} (d : ℕ) (tree : Tree r) : (traces d tree).card ≤ 3^d := by
  induction tree generalizing d with
  | leaf xs =>
    rw [traces,card_singleton]
    exact Nat.one_le_pow _ _ (by decide)
  | ask a b c iha ihb ihc =>
    cases d with
    | zero => simp [traces]
    | succ d =>
      rw [traces,pow_succ]
      apply (card_union_le _ _).trans
      have g := card_union_le (traces d a) (traces d b)
      have := iha d
      have := ihb d
      have := ihc d
      omega

def easy {h t : ℕ} (π : Inputs h t) (tree : Tree (rows h t)) : Prop :=
  ∃ xs ∈ traces (budget h t) tree, timely π (quota t) (budget h t) xs

/-- A single graph weighting defeats three quarters of an arbitrary finite
multiset of adaptive comparison trees at the specified budget. -/
theorem queue_bound (h t : ℕ) (hh : 0 < h) (n : ℕ) (alg : Fin n → Tree (rows h t)) :
    ∃ π : Inputs h t,
      (∀ u v w, Arc π u v w → 0 < w) ∧
      (∀ v, Walk π v (metric π v) ∧ ∀ d, Walk π v d → metric π v ≤ d) ∧
      4 * (univ.filter (fun i => easy (h := h) (t := t) π (alg i))).card ≤ n := by
  let plans (i : Fin n) : Scripts h t := (traces (budget h t) (alg i)).image strip
  have cap (i) : (plans i).card ≤ 3^(budget h t) := card_image_le.trans (size _ _)
  obtain ⟨π,hard⟩ := hard_input h t hh n plans cap
  refine ⟨π,fun _ _ _ a => (arc_bound a).1, exact_metric π,?_⟩
  apply le_trans _ hard
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨xs,hx,ok⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,strip xs,mem_image.mpr ⟨xs,hx,rfl⟩,gives_success ok⟩

#print axioms size
#print axioms queue_bound
end QueueChain
