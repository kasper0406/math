import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite path counts for nonadaptive relaxation lists. A path is
identified by its vertices at times 0 through l. Edges in each block
have one price looking forward and another looking backward. -/
namespace SparseWords
noncomputable section
open Finset
open scoped Classical
variable {V A : Type} [Fintype V]

def Unique (P : Finset A) (x : A → ℕ → V) (l : ℕ) :=
  ∀ a ∈ P, ∀ b ∈ P, (∀ i ≤ l, x a i = x b i) → a = b

def mass (x : A → ℕ → V) (F : ℕ → V → V → ℕ) (l : ℕ) (a : A) :=
  ∏ i ∈ range l, F i (x a i) (x a (i+1))

variable {P : Finset A} {x : A → ℕ → V} {l D : ℕ} {F G : ℕ → V → V → ℕ}

theorem one_start (uniq : Unique P x l) (v : V) (start : ∀ a ∈ P, x a 0 = v)
    (row : ∀ i < l, ∀ u, ∑ w, F i u w ≤ D) :
    ∑ a ∈ P, mass x F l a ≤ D ^ l := by
  induction l generalizing P x F v with
  | zero =>
    have h : P.card ≤ 1 := card_le_one.mpr (fun a ha b hb => uniq a ha b hb
      (fun i hi => by obtain rfl : i = 0 := (by omega); exact (start a ha).trans (start b hb).symm))
    simpa [mass] using h
  | succ l ih =>
    rw [← sum_fiberwise P (fun a => x a 1),pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left (D^l) (row 0 (by omega) v))
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    let Q := P.filter (fun a => x a 1 = w)
    let y := fun a i => x a (i+1)
    let H := fun i => F (i+1)
    have u : Unique Q y l := by
      intro a ha b hb same
      have aa := (mem_filter.mp ha).1
      have bb := (mem_filter.mp hb).1
      refine uniq a aa b bb ?_
      rintro (_|i) hi
      · exact (start a aa).trans (start b bb).symm
      · exact same i (by omega)
    have est := ih (F := H) u w (fun a ha => (mem_filter.mp ha).2)
      (fun i hi => row (i+1) (by omega))
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (F 0 v w) est)
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    unfold mass
    rw [prod_range_succ',start a (mem_filter.mp ha).1,(mem_filter.mp ha).2]

theorem forward (uniq : Unique P x l) (row : ∀ i < l, ∀ u, ∑ w, F i u w ≤ D) :
    ∑ a ∈ P, mass x F l a ≤ Fintype.card V * D ^ l := by
  rw [← sum_fiberwise P (fun a => x a 0),← card_univ,← sum_const_nat
    (f := fun _ : V => D ^ l) (fun _ _ => rfl)]
  refine sum_le_sum fun v _ => one_start ?_ v (fun _ h => (mem_filter.mp h).2) row
  exact fun a ha b hb => uniq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

theorem backward (uniq : Unique P x l) (col : ∀ i < l, ∀ v, ∑ u, G i u v ≤ D) :
    ∑ a ∈ P, mass x G l a ≤ Fintype.card V * D ^ l := by
  let y := fun a i => x a (l-i)
  let H := fun i v u => G (l-1-i) u v
  have inv : Unique P y l := by
    intro a ha b hb same
    refine uniq a ha b hb fun i hi => ?_
    have h := same (l-i) (by omega)
    simpa only [y,show l-(l-i) = i by omega] using h
  refine le_trans (le_of_eq ?_) (forward (F := H) inv (D := D)
    (fun i hi => col (l-1-i) (by omega)))
  apply sum_congr rfl
  intro a _
  unfold mass
  rw [← prod_range_reflect _ l]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  simp only [H,y,show l - 1 - i + 1 = l - i by omega,
    show l - (i+1) = l - 1 - i by omega]

theorem two_sided (uniq : Unique P x l) (row : ∀ i < l, ∀ u, ∑ w, F i u w ≤ D)
    (col : ∀ i < l, ∀ v, ∑ u, G i u v ≤ D) (K : ℕ)
    (prod : ∀ a ∈ P, ∀ i < l, F i (x a i) (x a (i+1)) *
      G i (x a i) (x a (i+1)) = K*K) :
    P.card * K^l ≤ Fintype.card V * D^l := by
  have per (a) (ha : a ∈ P) : 2*K^l ≤ mass x F l a + mass x G l a := by
    have eq : mass x F l a * mass x G l a = K^l*K^l := by
      unfold mass
      rw [← prod_mul_distrib,← mul_pow, show (K*K)^l = ∏ _i ∈ range l, K*K by simp]
      exact prod_congr rfl (fun i hi => prod a ha i (mem_range.mp hi))
    have aux (a b k : ℕ) (e : a*b = k*k) : 2*k ≤ a+b := by
      by_contra! h
      have lt := Nat.mul_self_lt_mul_self h
      nlinarith only [e,lt,sq_nonneg ((a : ℤ)-b)]
    exact aux _ _ _ eq
  have h := sum_le_sum per
  rw [sum_add_distrib] at h
  have both := h.trans (Nat.add_le_add (forward uniq row) (backward uniq col))
  rw [sum_const_nat (fun _ _ => rfl),← mul_assoc,mul_comm _ 2,mul_assoc] at both
  omega

def deg (E : V → V → Prop) (s : Finset V) (x : V) :=
  (s.filter (fun y => E x y)).card

def Thin (E : V → V → Prop) (r : ℕ) :=
  ∀ s : Finset V, ∑ x ∈ s, deg E s x ≤ s.card * r

variable {E : V → V → Prop} {r d : ℕ}
omit [Fintype V] in
theorem deg_sum (E : V → V → Prop) (s : Finset V) (x : V) :
    deg E s x = ∑ y ∈ s, if E x y then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  rfl

omit [Fintype V] in
theorem deg_sub {E F : V → V → Prop} {s t : Finset V} {x : V}
    (h : ∀ y, y ∈ s → E x y → y ∈ t ∧ F x y) : deg E s x ≤ deg F t x := by
  exact card_le_card (fun y hy => mem_filter.mpr (h y (mem_filter.mp hy).1 (mem_filter.mp hy).2))

omit [Fintype V] in
theorem peel (thin : Thin E r) (s : Finset V) (ne : s.Nonempty) :
    ∃ x ∈ s, deg E s x + deg (flip E) s x ≤ 2*r := by
  refine exists_le_of_sum_le ne ?_
  have rev : ∑ x ∈ s, deg (flip E) s x = ∑ x ∈ s, deg E s x := by
    simp_rw [deg_sum]
    exact sum_comm
  rw [sum_add_distrib,rev,sum_const_nat (fun _ _ => rfl)]
  nlinarith only [thin s]

omit [Fintype V] in
theorem coloring (thin : Thin E r) (s : Finset V) :
    ∃ red : V → V → Prop,
      (∀ x ∈ s, deg (fun x y => E x y ∧ red x y) s x ≤ 2*r) ∧
      (∀ y ∈ s, deg (fun y x => E x y ∧ ¬red x y) s y ≤ 2*r) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|ne
    · exact ⟨fun _ _ => False, by simp [h]⟩
    obtain ⟨a,ha,low⟩ := peel thin s ne
    obtain ⟨c,out,inc⟩ := ih _ (erase_ssubset ha)
    refine ⟨fun x y => x = a ∨ (y ≠ a ∧ c x y),?_,?_⟩
    · intro x hx
      by_cases eq : x = a
      · subst x
        have le : deg E s a ≤ 2*r := by omega
        exact le_trans (deg_sub (fun _ hy e => ⟨hy,e.1⟩)) le
      refine le_trans (deg_sub ?_) (out x (mem_erase.mpr ⟨eq,hx⟩))
      intro y ys e
      have cxy := e.2.resolve_left eq
      exact ⟨mem_erase.mpr ⟨cxy.1,ys⟩,e.1,cxy.2⟩
    · intro y hy
      by_cases eq : y = a
      · subst y
        have le : deg (flip E) s a ≤ 2*r := by omega
        exact le_trans (deg_sub (fun _ hx e => ⟨hx,e.1⟩)) le
      refine le_trans (deg_sub ?_) (inc y (mem_erase.mpr ⟨eq,hy⟩))
      intro x xs e
      exact ⟨mem_erase.mpr ⟨fun h => e.2 (.inl h),xs⟩,e.1,
        fun h => e.2 (.inr ⟨eq,h⟩)⟩

def toll (p q : Prop) := if p then (if q then 65536 else 1 : ℕ) else 0

theorem toll_budget (A B : V → V → Prop) (u : V)
    (all : deg A univ u ≤ 2*d) (red : deg (fun x y => A x y ∧ B x y) univ u ≤ 2*r)
    (ratio : 65536*r ≤ d) : ∑ x, toll (A u x) (B u x) ≤ 4*d := by
  have cmp : ∀ x : V, toll (A u x) (B u x) ≤
      (if A u x then 1 else 0) + 65536*(if A u x ∧ B u x then 1 else 0) := by
    intro x
    by_cases h : A u x <;> by_cases b : B u x <;> simp [h,b,toll]
  refine (sum_le_sum (s := univ) (fun x _ => cmp x)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have aa : (∑ x, if A u x then 1 else 0 : ℕ) ≤ 2*d := by rwa [← deg_sum]
  have rr : (∑ x, if A u x ∧ B u x then 1 else 0 : ℕ) ≤ 2*r := by
    rw [deg_sum] at red
    refine le_trans (le_of_eq ?_) red
    apply sum_congr rfl
    intro x _
    by_cases h : A u x ∧ B u x <;> simp [h]
  exact le_trans (Nat.add_le_add aa (Nat.mul_le_mul_left 65536 rr)) (by omega)

structure Block (E : V → V → Prop) (d r : ℕ) : Prop where
  thin : Thin E r
  out : ∀ x, deg E univ x ≤ 2*d
  inc : ∀ x, deg (flip E) univ x ≤ 2*d

theorem prices (block : Block E d r) (ratio : 65536*r ≤ d) :
    ∃ f g : V → V → ℕ, (∀ x, ∑ y, f x y ≤ 4*d) ∧ (∀ y, ∑ x, g x y ≤ 4*d) ∧
      ∀ x y, E x y → f x y * g x y = 256*256 := by
  obtain ⟨red,out,inc⟩ := coloring block.thin univ
  refine ⟨fun x y => toll (E x y) (red x y), fun x y => toll (E x y) (¬red x y),
    fun x => toll_budget E red x (block.out x) (out x (mem_univ _)) ratio,
    fun y => toll_budget (flip E) (fun y x => ¬red x y) y (block.inc y) (inc y (mem_univ _)) ratio, ?_⟩
  intro x y he
  by_cases h : red x y <;> simp [toll,h,he]

def code (l : ℕ) (σ : ℕ → ℕ) := (range l).image (fun i => i + σ i)

theorem code_le {σ τ : ℕ → ℕ} (mono : Monotone σ)
    (same : code l σ = code l τ) (i : ℕ) (hi : i < l)
    (past : ∀ j < i, σ j = τ j) (mt : Monotone τ) : σ i ≤ τ i := by
  have mem : i + τ i ∈ code l σ := same.symm ▸ mem_image_of_mem _ (mem_range.mpr hi)
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  rcases lt_or_ge j i with lt|ge
  · have := past j lt
    have := mt lt.le
    omega
  · have := mono ge
    omega

theorem decode {σ τ : ℕ → ℕ} (ms : Monotone σ) (mt : Monotone τ)
    (same : code l σ = code l τ) (i : ℕ) (hi : i < l) : σ i = τ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev := fun j (lt : j < i) => ih j lt (lt.trans hi)
    exact le_antisymm (code_le ms same i hi prev mt)
      (code_le mt same.symm i hi (fun j lt => (prev j lt).symm) ms)

variable {B : ℕ → V → V → Prop}
def Fits (B : ℕ → V → V → Prop) (x : A → ℕ → V) (l : ℕ) (a : A) (σ : ℕ → ℕ) :=
  Monotone σ ∧ ∀ i < l, σ i < l ∧ B (σ i) (x a i) (x a (i+1))

theorem fixed_assignment (uniq : Unique P x l) (ratio : 65536*r ≤ d)
    (blocks : ∀ j, Block (B j) d r) (σ : ℕ → ℕ)
    (good : ∀ a ∈ P, ∀ i < l, B (σ i) (x a i) (x a (i+1))) :
    P.card * 256^l ≤ Fintype.card V * (4*d)^l := by
  choose f g h using fun j => prices (blocks j) ratio
  apply two_sided (F := fun i => f (σ i)) (G := fun i => g (σ i)) uniq
    (fun i _ => (h (σ i)).1) (fun i _ => (h (σ i)).2.1) 256
  exact fun a ha i hi => (h (σ i)).2.2 _ _ (good a ha i hi)

theorem schedule (uniq : Unique P x l) (ratio : 65536*r ≤ d)
    (blocks : ∀ j, Block (B j) d r)
    (covered : ∀ a ∈ P, ∃ σ, Fits B x l a σ) :
    P.card * 256^l ≤ 4^l * (Fintype.card V * (4*d)^l) := by
  let keys := (range (2*l)).powerset
  let Q := fun t => P.filter (fun a => ∃ σ, Fits B x l a σ ∧ code l σ = t)
  have incl : P ⊆ keys.biUnion Q := by
    intro a ha
    obtain ⟨σ,ms,vis⟩ := covered a ha
    refine mem_biUnion.mpr ⟨code l σ,mem_powerset.mpr ?_,
      mem_filter.mpr ⟨ha,σ,⟨ms,vis⟩,rfl⟩⟩
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have lt := mem_range.mp hi
    have := (vis i lt).1
    exact mem_range.mpr (by omega)
  have budget (t : Finset ℕ) :
      (Q t).card * 256^l ≤ Fintype.card V * (4*d)^l := by
    rcases (Q t).eq_empty_or_nonempty with nil|⟨a,ha⟩
    · simp [nil]
    obtain ⟨_,σ,⟨ms,_⟩,eq⟩ := mem_filter.mp ha
    refine fixed_assignment (x := x) ?_ ratio blocks σ ?_
    · exact fun a ha b hb => uniq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    intro b hb i hi
    obtain ⟨_,τ,⟨mt,vis⟩,et⟩ := mem_filter.mp hb
    rw [decode ms mt (eq.trans et.symm) i hi]
    exact (vis i hi).2
  have size : keys.card = 4^l := by
    simp only [keys,card_powerset,card_range,pow_mul,show (2:ℕ)^2 = 4 by decide]
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card incl).trans card_biUnion_le)) ?_
  rw [sum_mul,← size,← sum_const_nat (f := fun _ : Finset ℕ =>
    Fintype.card V * (4*d)^l) (fun _ _ => rfl)]
  exact sum_le_sum (fun t _ => budget t)

theorem fraction {all : ℕ}
    (abundant : d^l ≤ 2*all*4^l)
    (uniq : Unique P x l) (ratio : 65536*r ≤ d)
    (blocks : ∀ j, Block (B j) d r)
    (covered : ∀ a ∈ P, ∃ σ, Fits B x l a σ) :
    4^l * P.card ≤ 2 * Fintype.card V * all := by
  have est := schedule uniq ratio blocks covered
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 64^l by exact pow_pos (by decide) _)
  calc
    _ = P.card * 256^l := by rw [show (256:ℕ) = 4*64 by decide,mul_pow]; ring
    _ ≤ _ := est
    _ = Fintype.card V * 16^l * d^l := by rw [show (16:ℕ) = 4*4 by decide,mul_pow,mul_pow]; ring
    _ ≤ Fintype.card V * 16^l * (2 * all * 4^l) := Nat.mul_le_mul_left _ abundant
    _ = _ := by rw [show (64:ℕ) = 16*4 by decide, mul_pow]; ring

#print axioms two_sided
#print axioms coloring
#print axioms prices
#print axioms decode
#print axioms fixed_assignment
#print axioms schedule
#print axioms fraction
end
end SparseWords
