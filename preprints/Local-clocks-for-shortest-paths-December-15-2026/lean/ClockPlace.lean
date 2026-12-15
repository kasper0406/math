import ClockFront
namespace AlarmSSSP
noncomputable section

/-- The selected instant may also be the minimum priority key, earlier than
the first alarm. Refresh from the head with preceding width zero. -/
theorem combined_tick {bs : List Band} {t T : ℝ} (ok : Good t 0 t bs) (le : t ≤ T) :
    Good T 0 T (refresh T 0 bs) ∧ List.Forall₂ Change bs (refresh T 0 bs) := by
  exact ⟨by simpa using refresh_ok ok le le_rfl, refresh_work ok⟩

/-- Discharging a key at or below three units or retaining the key between
two and eleven units above its deadline. Indices count levels above the base. -/
def place (T c : ℝ) (u : ℕ → ℝ) : ℕ → Option ℕ
  | 0 => if c ≤ T + 3*u 0 then none else some 0
  | i+1 => if c ≤ T + 3*u (i+1) then place T c u i else some (i+1)

theorem place_ok {T c : ℝ} {u d : ℕ → ℝ} {i : ℕ}
    (scale : ∀ j, u (j+1) = 2*u j) (pos : ∀ j, 0 < u j)
    (deadline : ∀ j, T ≤ d j ∧ d j ≤ T + u j) (hi : c ≤ d i + 11*u i) :
    match place T c u i with
    | none => c ≤ T + 3*u 0
    | some j => j ≤ i ∧ d j + 2*u j < c ∧ c ≤ d j + 11*u j := by
  induction i with
  | zero =>
    rw [place]
    split_ifs
    · next h => exact h
    · exact ⟨le_rfl,by linarith [(deadline 0).2],hi⟩
  | succ i ih =>
    rw [place]
    split_ifs
    · specialize ih (by linarith [scale i,(deadline i).1,pos i])
      cases he : place T c u i with
      | none => simpa [he] using ih
      | some j =>
        rw [he] at ih
        exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
    · exact ⟨le_rfl,by linarith [(deadline (i+1)).2],hi⟩

/-- A new offer lies above the immediate threshold for the head. Its
first admissible level is the lower of the two maximum incident levels. -/
theorem offer_window {T a b h w x D : ℝ}
    (base : 0 < b) (edge : b ≤ w) (range : w < 2*h)
    (tail : a ≤ h) (lo : T ≤ x) (hi : x ≤ T + 3*a) (d : T ≤ D) :
    T+3*b < x+4*w ∧ x+4*w ≤ D+11*h := by
  constructor <;> linarith

theorem pending_offer {T c : ℝ} {u d : ℕ → ℝ} {i : ℕ}
    (scale : ∀ j, u (j+1) = 2*u j) (pos : ∀ j, 0 < u j)
    (deadline : ∀ j, T ≤ d j ∧ d j ≤ T + u j)
    (lo : T+3*u 0 < c) (hi : c ≤ d i + 11*u i) :
    ∃ j, place T c u i = some j ∧ j ≤ i ∧ d j + 2*u j < c ∧ c ≤ d j + 11*u j := by
  have p := place_ok scale pos deadline hi
  cases h : place T c u i with
  | none => rw [h] at p; exact False.elim (lo.not_ge p)
  | some j => rw [h] at p; exact ⟨j,rfl,p⟩

theorem refresh_charge (x y : Record) {i : ℕ} (same : x.band.width = y.band.width)
    (key : y.key ≤ x.key) {T a : ℝ}
    (preceding : 2*a ≤ x.band.width) (reach : x.band.due ≤ T+a)
    (reset : y.band.due = T+x.band.width) :
    Charge (.waiting i x) 1 (.waiting i y) := by
  exact .stay le_rfl same key (by norm_num; linarith)

theorem carry_charge (x y : Record) {i : ℕ} (same : x.band.width = y.band.width)
    (key : y.key ≤ x.key) (stable : x.band.due ≤ y.band.due) :
    Charge (.waiting i x) 0 (.waiting i y) := by
  exact .stay (by decide) same key (by norm_num; linarith)

#print axioms combined_tick
#print axioms place_ok
#print axioms offer_window
#print axioms pending_offer
#print axioms refresh_charge
#print axioms carry_charge
end
end AlarmSSSP
