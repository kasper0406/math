import CycleCut

/-! Local cutoffs for directed shortest paths. A single vertex changes
its own cutoff. Only incoming offers from settled tails are needed. -/
namespace CycleSSSP.Strips
noncomputable section
variable {V : Type} {E : Graph V} {P D Q : Labels V} {l T U : V → ℝ}
variable {a t c : ℝ} {v : V}

def Feasible (E : Graph V) (T : V → ℝ) :=
  ∀ x y w, E x y w → T y ≤ T x+w

def Exact (E : Graph V) (P : Labels V) (T : V → ℝ) (D : Labels V) :=
  ∀ x z, D x z ↔ Best E P (T x) x z

theorem init (f : Feasible E l) (start : ∀ x z, P x z → l x ≤ z) :
    Exact E P l (fun _ _ => False) := by
  intro x z
  refine ⟨False.elim,?_⟩
  rintro ⟨p,h,least⟩
  apply not_lt.mpr _ h
  clear h least
  induction p with
  | start s => exact start _ _ s
  | step _ edge ih => exact (f _ _ _ edge).trans (add_le_add_left ih _)

/-- Small reduced lengths into this vertex have already advanced this pass.
For all other incoming edges the reduced length pays for the increment. -/
theorem legal (f : Feasible E l)
    (now : Feasible E T) (next : U v = l v+t+a)
    (others : ∀ x, x ≠ v → U x = T x) (le : T v ≤ U v)
    (all : ∀ x, l x+t ≤ U x)
    (earlier : ∀ x w, E x v w → l x + w < l v + a → l x+t+a ≤ U x) :
    Feasible E U := by
  intro x y w edge
  by_cases yv : y = v
  · subst y
    rcases lt_or_ge (l x + w) (l v + a) with h|h
    · linarith [f _ _ _ edge,earlier _ _ edge h]
    · linarith [all x]
  · have step := now _ _ _ edge
    rw [others y yv]
    by_cases xv : x = v
    · subst x
      linarith
    · rw [others x xv]
      exact step

theorem attained (d : Exact E P T D) (o : Offer E P D v c) : Walk E P v c := by
  rcases o with s|⟨x,z,w,m,e,rfl⟩
  · exact .start s
  · exact .step (((d _ _).mp m).1) e

/-- Only the minimum offer is needed. A shortest path to the updated
vertex cannot use its own positive self-loop as its final edge. -/
theorem candidates (pos : ∀ x w, E x x w → 0 < w)
    (d : Exact E P T D) (f : Feasible E U) (others : ∀ x, x ≠ v → U x = T x)
    (b : Best E P (U v) v c) : Offer E P D v c := by
  obtain ⟨p,h,m⟩ := b
  cases p with
  | start s => exact Or.inl s
  | @step x y z w p edge =>
    have ne : x ≠ v := by
      intro eq
      subst x
      linarith [m _ p,pos _ _ edge]
    have low : z < T x := by linarith [f _ _ _ edge,others _ ne]
    have best : Best E P (T x) x z := by
      refine ⟨p,low,?_⟩
      intro t q
      linarith [m _ (.step q edge)]
    exact Or.inr ⟨_,_,_,(d _ _).mpr best,edge,rfl⟩

/-- In a finite graph with a finite set of actual starts every walk
dominates a best one. We use exactly that existence statement. -/
def Minima (E : Graph V) (P : Labels V) :=
  ∀ x z, Walk E P x z → ∃ t, Walk E P x t ∧ ∀ u, Walk E P x u → t ≤ u

theorem change (minima : Minima E P) (pos : ∀ x w, E x x w → 0 < w)
    (d : Exact E P T D) (f : Feasible E U) (others : ∀ x, x ≠ v → U x = T x)
    (keep : ∀ x z, x ≠ v → (Q x z ↔ D x z))
    (offer : ∀ z, Q v z ↔ Least (Offer E P D) v z ∧ z < U v) :
    Exact E P U Q := by
  intro x z
  by_cases ne : x ≠ v
  · rw [keep _ _ ne,d _ _,others x ne]
  have := not_not.mp ne
  subst x
  rw [offer]
  constructor
  · rintro ⟨⟨o,m⟩,h⟩
    have p := attained d o
    obtain ⟨t,q,j⟩ := minima _ _ p
    have b : Best E P (U v) v t := ⟨q,(j _ p).trans_lt h,j⟩
    have le := m t (candidates pos d f others b)
    exact ⟨p,h,fun u r => le.trans (j _ r)⟩
  · intro b
    exact ⟨⟨candidates pos d f others b,fun _ o => b.2.2 _ (attained d o)⟩,b.2.1⟩

theorem skip (d : Exact E P T D) (others : ∀ x, x ≠ v → U x = T x)
    (le : T v ≤ U v) (done : D v c) : Exact E P U D := by
  intro x z
  by_cases ne : x ≠ v
  · rw [others x ne,d _ _]
  have := not_not.mp ne
  subst x
  rw [d _ _]
  obtain ⟨p,h,_⟩ := (d _ _).mp done
  exact ⟨fun b => ⟨b.1,b.2.1.trans_le le,b.2.2⟩,
    fun b => ⟨b.1,(b.2.2 _ p).trans_lt h,b.2.2⟩⟩

/-- Comparing two real offsets never needs subtraction in the algorithm. -/
theorem offset {x y p q : ℝ} : x-y < p-q ↔ x+q < p+y := by
  constructor <;> intro h <;> linarith

/-- The cheapest pending reduced offer bounds the reduced cost of every
walk ending at a free vertex. Induct from the last settled prefix. -/
theorem pending_lower (f : Feasible E l) (d : Exact E P T D)
    (bound : ∀ x z, Free D x → Offer E P D x z → l x+t ≤ z)
    (walk : Walk E P v c) (free : Free D v) : l v+t ≤ c := by
  induction walk with
  | start s => exact bound _ _ free (Or.inl s)
  | @step u v z w p edge ih =>
    by_cases h : Free D u
    · linarith [ih h,f _ _ _ edge]
    · unfold Free at h
      obtain ⟨x,m⟩ := not_not.mp h
      have j := ((d _ _).mp m).2.2 z p
      have b := bound v (x+w) free (Or.inr ⟨u,x,w,m,edge,rfl⟩)
      linarith

theorem jump (f : Feasible E l) (d : Exact E P T D)
    (inc : ∀ x, T x ≤ l x+t)
    (bound : ∀ x z, Free D x → Offer E P D x z → l x+t ≤ z) :
    Exact E P (fun x => l x+t) D := by
  intro x z
  constructor
  · intro m
    obtain ⟨p,h,j⟩ := (d _ _).mp m
    exact ⟨p,h.trans_le (inc x),j⟩
  · rintro ⟨p,h,j⟩
    by_cases free : Free D x
    · exact False.elim ((not_lt.mpr (pending_lower f d bound p free)) h)
    · unfold Free at free
      obtain ⟨y,m⟩ := not_not.mp free
      obtain ⟨q,b,_⟩ := (d _ _).mp m
      exact (d _ _).mpr ⟨p,(j _ q).trans_lt b,j⟩

#print axioms offset
#print axioms pending_lower
#print axioms jump
#print axioms init
#print axioms legal
#print axioms attained
#print axioms candidates
#print axioms change
#print axioms skip
end
end CycleSSSP.Strips
