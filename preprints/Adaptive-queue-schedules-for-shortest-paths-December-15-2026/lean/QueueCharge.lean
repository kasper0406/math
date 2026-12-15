import QueueChain

namespace QueueChain
open Finset
open scoped Classical

/-- After h correct extractions on this chain we allow an immediate stop.
At a late stage even arbitrary out-of-order scans are allowed. -/
inductive Service (h : ℕ) (costly late : ℕ → Prop) : State → ℕ → Prop
  | stop {s w} (done : h ≤ s.k) : Service h costly late s w
  | next {s w j extra} (early : s.k < h) (mem : j ∈ s.q)
      (mode : late s.k ∨ h ≤ extra ∨ Free s j ∨ (j = s.k ∧ ¬costly s.k))
      (rest : Service h costly late (scan (2*h) s j) w) :
      Service h costly late s (pay (2*h) j + extra + w)

noncomputable def toll (costly : ℕ → Prop) (k : ℕ) :=
  ∑ j ∈ range k, if costly j then 1 else (0 : ℕ)

def potential (h : ℕ) (s : State) := ∑ j ∈ s.q.toFinset, (h-j)
noncomputable def saved (h : ℕ) (costly : ℕ → Prop) (k : ℕ) :=
  ∑ j ∈ range k, if costly j then 0 else h-j

theorem potential_step {h j : ℕ} {s : State} (mem : j ∈ s.q) :
    potential h s ≤ potential h (scan (2*h) s j) +
      (if Free s j then pay (2*h) j else h-j) := by
  let R := s.q.toFinset.erase j
  let S := (scan (2*h) s j).q.toFinset
  have sub : R ⊆ S := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact List.mem_toFinset.mpr (mem_fire.mpr (Or.inl ⟨List.mem_toFinset.mp hx, ne⟩))
  have startEq : potential h s = h-j + ∑ x ∈ R, (h-x) :=
    (add_sum_erase _ (fun x => h-x) (List.mem_toFinset.mpr mem)).symm
  rw [startEq]
  change _ ≤ (∑ x ∈ S, (h-x)) + _
  have weak := sum_le_sum_of_subset_of_nonneg (f := fun x => h-x) sub
    (fun _ _ _ => Nat.zero_le _)
  split
  · next free =>
      by_cases hj : j < 2*h
      · have ins : insert (j+1) R ⊆ S := by
          apply insert_subset_iff.mpr
          exact ⟨List.mem_toFinset.mpr (mem_fire.mpr (.inr ⟨rfl,hj⟩)),sub⟩
        have hn : j+1 ∉ R := by simp [R,show j+1 ∉ s.q from free]
        have big := sum_le_sum_of_subset_of_nonneg (f := fun x => h-x) ins
          (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert hn] at big
        simp only [pay,hj,↓reduceIte]
        omega
      · omega
  · omega

theorem clean_budget {h w : ℕ} {costly late : ℕ → Prop} {s : State}
    (service : Service h costly late s w) (none : ∀ j < h, ¬late j)
    (legal : Legal (2*h) s) (trunc : s.k ≤ h) :
    potential h s + saved h costly s.k ≤ w + saved h costly h := by
  induction service with
  | @stop s _ done =>
    have zero : potential h s = 0 := by
      apply sum_eq_zero
      intro j hj
      have := (legal.limits _ (List.mem_toFinset.mp hj)).1
      omega
    rw [zero,Nat.le_antisymm trunc done]
    omega
  | @next s w j extra early mem mode rest ih =>
    have step := ih (preserve legal mem) (by simp only [scan]; split <;> omega)
    have bound := potential_step (h := h) mem
    have mono : saved h costly s.k ≤ saved h costly (scan (2*h) s j).k := by
        simp only [scan,saved]
        split
        · rw [sum_range_succ]; omega
        · exact le_rfl
    rcases mode.resolve_left (none s.k early) with escape|free|⟨eq,hc⟩
    · split at bound <;> omega
    · rw [ite_eq_left free] at bound
      omega
    · subst j
      have eq : saved h costly (scan (2*h) s s.k).k = saved h costly s.k + (h-s.k) := by
        simp [saved,scan,sum_range_succ,hc]
      rw [eq] at step
      split at bound <;> omega

theorem prefix_charge {h w : ℕ} {costly late : ℕ → Prop}
    (service : Service h costly late (start (2*h)) w) (none : ∀ j < h, ¬late j) :
    (∑ j ∈ range h, if costly j then h-j else 0) ≤ w := by
  have paid := clean_budget service none (init _) (by simp [start])
  have sub : range h ⊆ (start (2*h)).q.toFinset := by
    intro i hi
    simp [start,mem_down]
    rw [mem_range] at hi
    omega
  have le : (∑ j ∈ range h, (h-j)) ≤ potential h (start (2*h)) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have both : (∑ j ∈ range h, if costly j then h-j else 0) + saved h costly h =
      ∑ j ∈ range h, (h-j) := by
    unfold saved
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  omega

theorem service_budget {h w : ℕ} {costly late : ℕ → Prop}
    (service : Service h costly late (start (2*h)) w) :
    h * toll costly h ≤ 16*w + h*(h/16) + h*h*toll late h := by
  by_cases small : ∀ j < h, ¬late j
  · let tail := (range h).filter (fun j => 16*(h-j) < h)
    have tiny : tail.card ≤ h/16 := by
      let f (i : ℕ) := h-1-i
      have inj : Set.InjOn f tail := by
        intro x hx y hy he
        have ax := mem_range.mp (mem_filter.mp hx).1
        have ay := mem_range.mp (mem_filter.mp hy).1
        unfold f at he
        omega
      have sub : tail.image f ⊆ range (h/16) := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have he := (mem_filter.mp hi).2
        have lt := mem_range.mp (mem_filter.mp hi).1
        rw [mem_range]
        unfold f
        omega
      have hh := card_le_card sub
      rwa [card_image_iff.mpr inj,card_range] at hh
    have est : h*toll costly h ≤ 16*(∑ j ∈ range h, if costly j then h-j else 0) +
        h*tail.card := by
      have e : tail.card = ∑ j ∈ range h, if 16*(h-j) < h then 1 else 0 := by
        rw [← sum_filter]; simp [tail]
      rw [e,toll,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split_ifs <;> simp; omega
    exact (est.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (prefix_charge service small))
      (Nat.mul_le_mul_left _ tiny))).trans (Nat.le_add_right _ _)
  · push Not at small
    obtain ⟨j,hj,hL⟩ := small
    have big : 1 ≤ toll late h := by
      unfold toll
      simpa [hL] using (single_le_sum (f := fun a => if late a then 1 else (0:ℕ))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    have cap : toll costly h ≤ h := by
      unfold toll
      exact (sum_le_card_nsmul _ _ 1 (fun _ _ => by split <;> omega)).trans (by simp)
    exact (Nat.mul_le_mul_left h cap).trans
      ((Nat.le_mul_of_pos_right _ big).trans (Nat.le_add_left _ _))

theorem exact_requires_progress {h : ℕ} {s : State} (legal : Legal (2*h) s)
    (finish : s.gap (2*h) = 0) : h ≤ s.k := by
  have := (legal.exactGap _ le_rfl).mp finish
  omega

#print axioms potential_step
#print axioms clean_budget
#print axioms prefix_charge
#print axioms service_budget
#print axioms exact_requires_progress
end QueueChain
