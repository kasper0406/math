import WindowCut

namespace WindowSSSP
noncomputable section
variable {V : Type}
def Rest (S : V → Prop) (D : Offers V) (x : V) := S x ∧ ¬ ∃ c, D x c

/-- Semantic recursion. A sweep supplies a safe shortened horizon and
upper offers. A time cut supplies the unexpired offers after relaxation. -/
inductive Run (d : V → ℝ) :
    Arcs V → (V → Prop) → ℝ → ℝ → Offers V → Offers V → Prop
  | empty {E S A B Q} (none : ∀ x z, ¬ Q x z) : Run d E S A B Q (fun _ _ => False)
  | leaf {S A B Q D} (selected : Minima Q D) :
      Run d (fun _ _ _ => False) S A B Q D
  | short {E F : Arcs V} {S A B Q D}
      (subset : ∀ x y w, F x y w → E x y w)
      (keep : ∀ x y w, E x y w → w < B-A → F x y w)
      (solve : Run d F S A B Q D) : Run d E S A B Q D
  | cut {E S A B Q D T R F} (a : A ≤ T) (b : T ≤ B)
      (first : Run d E S A T (fun x c => Q x c ∧ c < T) D)
      (pass : Delivery E S B Q D R)
      (second : Run d E (Rest S D) T B R F) :
      Run d E S A B Q (fun x z => D x z ∨ F x z)
  | sweep {E S A B Q D X Y R}
      (floor : ∀ v, S v → X ≤ d v)
      (same : ∀ x, Live d S A B x ↔ Live d S X Y x)
      (safe : ∀ x z, R x z → Live d S A B x ∧ d x ≤ z ∧ z < Y)
      (pass : ∀ x z, Q x z → z < Y → ∃ y, R x y ∧ y ≤ z)
      (solve : Run d E S X Y R D) : Run d E S A B Q D
  | split {E : Arcs V} {S : V → Prop} {A B} {Q D R F : Offers V} (C : V → Prop)
      (before : ∀ x y w, E x y w → Live d S A B x → Live d S A B y → C y → C x)
      (yes : Run d E (fun x => S x ∧ C x) A B (fun x z => Q x z ∧ C x) D)
      (pass : Delivery E S B Q D R)
      (no : Run d E (fun x => S x ∧ ¬ C x) A B R F) :
      Run d E S A B Q (fun x z => D x z ∨ F x z)

variable {d : V → ℝ} {S : V → Prop} {A B T : ℝ} {Q R D F : Offers V} {E : Arcs V}

theorem restrict_time (h : Cover d E S T B R) (left : Exact d S A T D) :
    Cover d E (Rest S D) T B R := by
  have yes (x) (l : Live d S T B x) : Live d (Rest S D) T B x := by
    refine ⟨⟨l.1,?_⟩,l.2⟩
    rintro ⟨z,m⟩
    exact (lt_irrefl _) (((left _ _).mp m).1.2.2.trans_le l.2.1)
  refine ⟨fun x z r => ⟨yes _ (h.safe x z r).1,(h.safe x z r).2⟩,?_⟩
  intro x l
  have w := h.all x ⟨l.1.1,l.2⟩
  clear l
  induction w with
  | start a q => exact .start (yes _ a) q
  | step _ e p eq a ih => exact .step ih e p eq (yes _ a)

theorem run_exact (r : Run d E S A B Q D) (tr : Triangle d E)
    (guard : ∀ x, S x → A ≤ d x) (h : Cover d E S A B Q) : Exact d S A B D := by
  induction r with
  | empty none =>
    intro x z
    refine ⟨False.elim,?_⟩
    rintro ⟨l,_⟩
    obtain ⟨y,q,_⟩ := (h.all x l).root
    exact none _ _ q
  | leaf chosen => exact base h chosen
  | short sub keep _ ih =>
    exact ih (fun x y w e => tr x y w (sub _ _ _ e)) guard (narrow h keep)
  | @cut E S A B Q D T R F a b _ pass _ ih₁ ih₂ =>
    have l := ih₁ tr guard (earlier h b)
    have g (x) (m : Rest S D x) : T ≤ d x := by
      by_contra! no
      exact m.2 ⟨_,(l x _).mpr ⟨⟨m.1,guard _ m.1,no⟩,rfl⟩⟩
    have right := ih₂ tr g (restrict_time (later h a tr guard l pass) l)
    refine combine a b l ?_
    intro x z
    rw [right x z]
    constructor
    · exact fun m => ⟨⟨m.1.1.1,m.1.2⟩,m.2⟩
    · rintro ⟨p,e⟩
      refine ⟨⟨⟨p.1,?_⟩,p.2⟩,e⟩
      rintro ⟨y,m⟩
      exact (lt_irrefl _) (((l _ _).mp m).1.2.2.trans_le p.2.1)
  | sweep floor same safe pass _ ih =>
    intro x z
    rw [ih tr floor (adjust h same safe pass) x z, same x]
  | split C before _ pass _ ih₁ ih₂ =>
    have l := ih₁ tr (fun x a => guard x a.1) (component h before)
    have r := ih₂ tr (fun x a => guard x a.1) (downstream h tr guard l pass)
    intro x z
    simp only [l x z,r x z]
    constructor
    · rintro (⟨p,e⟩|⟨p,e⟩) <;> exact ⟨⟨p.1.1,p.2⟩,e⟩
    · rintro ⟨p,e⟩
      by_cases a : C x
      · exact Or.inl ⟨⟨⟨p.1,a⟩,p.2⟩,e⟩
      · exact Or.inr ⟨⟨⟨p.1,a⟩,p.2⟩,e⟩

#print axioms restrict_time
#print axioms run_exact
end
end WindowSSSP
