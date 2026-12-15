import ClockCredit

namespace AlarmSSSP
noncomputable section
variable {V : Type} (E : V → V → ℝ → Prop) (s : V)

inductive Path : V → ℝ → Prop
  | start : Path s 0
  | step {u v d w} : Path u d → E u v w → Path v (d+w)

def Best (v : V) (x : ℝ) :=
  Path E s v x ∧ ∀ z, Path E s v z → x ≤ z

/-- S contains the vertices already settled. Q indexes minimum offers by head. -/
structure Front (S : V → Prop) (Q : V → ℝ → Prop) : Prop where
  root : S s
  witness : ∀ v c, Q v c → ¬ S v ∧ Path E s v c
  cover : ∀ u v d w, S u → ¬ S v → Path E s u d → E u v w →
    ∃ c, Q v c ∧ c ≤ d+w

variable {E s} {S : V → Prop} {Q : V → ℝ → Prop} {t : ℝ} {μ : V → ℝ}
variable (pos : ∀ u v w, E u v w → 0 ≤ w)
include pos in
theorem beyond (f : Front E s S Q) (bound : ∀ v c, Q v c → t ≤ c)
    {v d} (p : Path E s v d) (out : ¬ S v) : t ≤ d := by
  induction p with
  | start => exact False.elim (out f.root)
  | @step u v d w path edge ih =>
    by_cases h : S u
    · obtain ⟨c,m,le⟩ := f.cover u v d w h out path edge
      exact (bound _ _ m).trans le
    · exact (ih h).trans (le_add_of_nonneg_right (pos _ _ _ edge))

include pos in
theorem settle (f : Front E s S Q) (bound : ∀ v c, Q v c → t ≤ c)
    (floor : ∀ u v w, E u v w → 4*μ v ≤ w) (positive : ∀ v, 0 ≤ μ v)
    {v c} (q : Q v c) (soon : c ≤ t+3*μ v)
    (unique : ∀ v x y, Q v x → Q v y → x = y) : Best E s v c := by
  obtain ⟨out,path⟩ := f.witness _ _ q
  refine ⟨path,?_⟩
  intro z p
  cases p with
  | start => exact False.elim (out f.root)
  | @step u v d w path edge =>
    by_cases h : S u
    · obtain ⟨r,m,le⟩ := f.cover _ _ _ _ h out path edge
      exact (unique _ _ _ q m).le.trans le
    · have h1 := beyond pos f bound path h
      linarith [floor u v w edge,positive v]

def Forward (E : V → V → ℝ → Prop) (Q A : V → ℝ → Prop) (v : V) (q : ℝ) :=
  Q v q ∨ ∃ u c w, A u c ∧ E u v w ∧ q = c+w

def Later (S : V → Prop) (A : V → ℝ → Prop) (v : V) :=
  S v ∨ ∃ c, A v c

/-- The new frontier retains the least old or new offer at each remaining head. -/
def Minima (S : V → Prop) (offers R : V → ℝ → Prop) :=
  (∀ v q, R v q → ¬ S v ∧ offers v q) ∧
  (∀ v q, ¬ S v → offers v q → ∃ z, R v z ∧ z ≤ q) ∧
  ∀ v q z, R v q → R v z → q = z

theorem update_front {A R : V → ℝ → Prop} (f : Front E s S Q)
    (exact : ∀ v c, A v c → Best E s v c)
    (mins : Minima (Later S A) (Forward E Q A) R) :
    Front E s (Later S A) R := by
  refine ⟨Or.inl f.root,?_,?_⟩
  · intro v c h
    obtain ⟨out,hq⟩ := mins.1 _ _ h
    refine ⟨out,?_⟩
    rcases hq with old|⟨u,a,w,ha,e,rfl⟩
    · exact (f.witness _ _ old).2
    · exact .step (exact _ _ ha).1 e
  · intro u v d w finished free p edge
    rcases finished with old|⟨a,m⟩
    · obtain ⟨c,q,hc⟩ := f.cover _ _ _ _ old (fun x => free (Or.inl x)) p edge
      obtain ⟨z,hz,le⟩ := mins.2.1 _ _ free (Or.inl q)
      exact ⟨z,hz,le.trans hc⟩
    · obtain ⟨z,hz,le⟩ := mins.2.1 v (a+w) free (Or.inr ⟨u,a,w,m,edge,rfl⟩)
      exact ⟨z,hz,le.trans (add_le_add_left ((exact _ _ m).2 _ p) _)⟩

theorem empty_front (f : Front E s S Q) (empty : ∀ v c, ¬ Q v c)
    {v d} (p : Path E s v d) : S v := by
  induction p with
  | start => exact f.root
  | step prev edge ih =>
    by_contra no
    obtain ⟨z,m,_⟩ := f.cover _ _ _ _ ih no prev edge
    exact empty _ _ m

/-- A semantic execution starts with the source settled. A tick may settle
no vertices. All outgoing offers of the chosen batch are applied together. -/
inductive Execution (E : V → V → ℝ → Prop) (s : V) (μ : V → ℝ) :
    (V → Prop) → (V → ℝ → Prop) → (V → ℝ → Prop) → Prop
  | init {Q : V → ℝ → Prop} (initQ : Minima (· = s) (E s) Q) : Execution E s μ (· = s) Q
      (fun v c => v = s ∧ c = 0)
  | tick {S : V → Prop} {Q D A R : V → ℝ → Prop} {bs : List Band} {t T : ℝ}
      (previous : Execution E s μ S Q D)
      (clocks : Good t 0 t bs)
      (gate : ∀ b rest, bs = b::rest → T ≤ b.due+b.width)
      (ready : ∀ v c, Q v c →
        (μ v = 0 ∧ T ≤ c) ∨ ∃ k ∈ bs, k.due+2*k.width < c)
      (batch : ∀ v c, A v c → Q v c ∧ c ≤ T+3*μ v)
      (update : Minima (Later S A) (Forward E Q A) R) :
      Execution E s μ (Later S A) R (fun v c => D v c ∨ A v c)

variable {D : V → ℝ → Prop}

include pos in
theorem path_pos {v c} (p : Path E s v c) : 0 ≤ c := by
  induction p with
  | start => exact le_rfl
  | step _ edge ih => exact add_nonneg ih (pos _ _ _ edge)

include pos in
theorem execution_ok (floor : ∀ u v w, E u v w → 4*μ v ≤ w) (positive : ∀ v, 0 ≤ μ v)
    (r : Execution E s μ S Q D) :
    Front E s S Q ∧ (∀ v c d, Q v c → Q v d → c = d) ∧
    (∀ v, S v → ∃ c, D v c) ∧ ∀ v c, D v c → Best E s v c := by
  induction r with
  | @init Q m =>
    refine ⟨⟨rfl,?_,?_⟩,m.2.2,fun v eq => ⟨0,eq,rfl⟩,?_⟩
    · intro v q h
      obtain ⟨a,b⟩ := m.1 _ _ h
      exact ⟨a,by simpa using Path.step (Path.start (E:=E) (s:=s)) b⟩
    · intro u v d w same out p edge
      change u = s at same
      subst u
      obtain ⟨z,q,h⟩ := m.2.1 _ _ out edge
      exact ⟨z,q,h.trans (le_add_of_nonneg_left (path_pos pos p))⟩
    · rintro v c ⟨rfl,rfl⟩
      exact ⟨.start,fun _ p => path_pos pos p⟩
  | @tick S Q D A R bs t T _ ck gate ready picked update ih =>
    obtain ⟨f,uniq,dom,correct⟩ := ih
    have bound (v c) (q : Q v c) : T ≤ c := by
      rcases ready v c q with a | ⟨k,mem,lt⟩
      · exact a.2
      · cases bs with
        | nil => simp at mem
        | cons b bs => exact (gate b bs rfl).trans (before_key ck mem lt).le
    have sure (v c) (x : A v c) : Best E s v c :=
      settle pos f bound floor positive (picked _ _ x).1 (picked _ _ x).2 uniq
    refine ⟨update_front f sure update, update.2.2, ?_, ?_⟩
    · rintro v (fixed|⟨c,a⟩)
      · obtain ⟨c,d⟩ := dom _ fixed
        exact ⟨c,Or.inl d⟩
      · exact ⟨c,Or.inr a⟩
    · exact fun v c h => h.elim (correct v c) (sure v c)

include pos in
theorem exact_at_stop (floor : ∀ u v w, E u v w → 4*μ v ≤ w)
    (positive : ∀ v, 0 ≤ μ v) (r : Execution E s μ S Q D) (empty : ∀ v c, ¬ Q v c) :
    (∀ v c, D v c → Best E s v c) ∧ ∀ v d, Path E s v d → ∃ c, D v c := by
  obtain ⟨f,_,dom,correct⟩ := execution_ok pos floor positive r
  exact ⟨correct,fun _ _ p => dom _ (empty_front f empty p)⟩

#print axioms beyond
#print axioms settle
#print axioms update_front
#print axioms execution_ok
#print axioms exact_at_stop
end
end AlarmSSSP
