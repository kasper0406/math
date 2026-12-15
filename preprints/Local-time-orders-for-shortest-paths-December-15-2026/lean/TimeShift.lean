import TimeRoute

namespace CycleSSSP.Appointments
noncomputable section
variable {V : Type} (E : Graph V) (p d : V → ℝ) (b : ℕ)

/-- Offsets exist along a selected tight path. Neither the offsets nor
the selected endpoints are supplied to the algorithm. -/
inductive Drift (a : V → ℝ) : V → ℝ → Prop
  | start {x l} : a x = d x → Drift a x l
  | step {x y w l m} : Drift a x l → E x y w → d y = d x+w → l ≤ m →
      Good p (fun v => d v+m) b x y w → Drift a y m

variable {E p d b} {s : Schedule E p b} {f : ℕ → V → ℝ}

theorem later {x y : V} {w c t u l m : ℝ} {rank : V → ℕ}
    (tight : d y = d x+w) (first : Window (d x+l) w t)
    (next : Window (d y+m) c u) (inc : l ≤ m)
    (ord : w = 0 → rank x < rank y) :
    t < u ∨ (t = u ∧ tag rank x w < tag rank y c) := by
  rcases inc.eq_or_lt with same|lt
  · subst m
    exact ordered (d:=fun v => d v+l) (x:=x) (y:=y) (by linarith) first next ord
  rcases next.2 with r|⟨_,r⟩ <;> exact Or.inl (by linarith [first.1])

theorem drift_exact (pos : Nonneg E) (r : Run E p d b s f) {x : V} {l : ℝ}
    (path : Drift E p d b (f 0) x l) :
    f s.N x = d x ∧ ∀ y w t m, E x y w → Scheduled p b x y w t →
      Window (d x+m) w t → l ≤ m → f (s.idx x y w t) x = d x := by
  induction path with
  | @start x l h =>
    have early (i) (hi : i ≤ s.N) := le_antisymm ((r.mono 0 i (Nat.zero_le _) hi x).trans_eq h)
      (r.low _ hi x)
    exact ⟨early _ le_rfl,fun _ _ _ _ a g _ _ => early _ (s.existsAt _ _ _ _ a g).le⟩
  | @step x y w l m _ e tight inc g ih =>
    have shift : d y+m = d x+m+w := by linarith
    obtain ⟨t,a,h⟩ := can_send (d:=fun v => d v+m) (pos _ _ _ e) shift g
    have pay := r.fire _ _ _ _ e a
    rw [ih.2 _ _ _ _ e a h inc,← tight] at pay
    have early (i) (hi : i ≤ s.N) (lt : s.idx x y w t < i) :=
      le_antisymm ((r.mono _ _ lt hi y).trans pay) (r.low _ hi y)
    refine ⟨early _ le_rfl (s.existsAt _ _ _ _ e a),?_⟩
    intro z c u n arc v k le
    have ht := later (rank:=s.rank) tight h k le (fun eq => s.zero _ _ (eq ▸ e))
    exact early _ (s.existsAt _ _ _ _ arc v).le (s.incident _ _ _ _ _ _ _ e arc a v ht)

/-- Greedy intersection test for ordered offsets, one interval per arc. -/
theorem offsets {n : ℕ} (a z : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → j ≤ n → a i ≤ z j) :
    ∃ c : ℕ → ℝ, (∀ i, i ≤ n → a i ≤ c i ∧ c i ≤ z i) ∧
      (∀ i j, i ≤ j → j ≤ n → c i ≤ c j) := by
  let c : ℕ → ℝ := Nat.rec (motive:=fun _ => ℝ) (a 0) (fun k t => max t (a (k+1)))
  have inc : Monotone c := monotone_nat_of_le_succ (fun i => le_max_left _ _)
  have lo : ∀ i, a i ≤ c i := by
    rintro (_|i)
    · exact le_rfl
    · exact le_max_right _ _
  have hi : ∀ i j, i ≤ j → j ≤ n → c i ≤ z j := by
    intro i
    induction i with
    | zero => exact fun j l w => h _ _ l w
    | succ i ih =>
      intro j l w
      exact max_le (ih _ (by omega) w) (h _ _ l w)
  exact ⟨c,fun i v => ⟨lo _,hi i i le_rfl v⟩,fun _ _ e _ => inc e⟩

#print axioms later
#print axioms drift_exact
#print axioms offsets
end
end CycleSSSP.Appointments
