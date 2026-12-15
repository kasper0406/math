import WindowPaths
import WindowVariation

namespace WindowSSSP
noncomputable section
variable {V : Type} (E : Arcs V) (S : V → Prop) (Q : Offers V)

/-- Unweighted forward search within the unsettled subgraph. -/
inductive Hops : V → ℕ → Prop
  | start {v z} : Q v z → Hops v 0
  | step {u v w k} : Hops u k → E u v w → S v → Hops v (k+1)

variable {E S Q} {d : V → ℝ} {a p A B : ℝ} {v : V} {k : ℕ}

theorem enough (h : Cover d E S A B Q) (short : B ≤ A+2*p)
    (floor : ∀ x y w, E x y w → 2*a ≤ w) (l : Live d S A B v) :
    ∃ k, Hops E S Q v k ∧ (k : ℝ)*a < p := by
  have t := h.all v l
  suffices go : ∃ k, Hops E S Q v k ∧ A+2*(k : ℝ)*a ≤ d v by
    obtain ⟨i,u,b⟩ := go
    exact ⟨i,u,by linarith [l.2.2]⟩
  clear l
  induction t with
  | start m q => exact ⟨0,.start q,by rw [Nat.cast_zero]; linarith [m.2.1]⟩
  | step _ e _ eq m ih =>
    obtain ⟨i,u,b⟩ := ih
    refine ⟨i+1,.step u e m.1,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith [floor _ _ _ e]

theorem near (h : Cover d E S A B Q) (tr : Triangle d E)
    (upper : ∀ x y w, E x y w → w ≤ 8*a)
    (walk : Hops E S Q v k) :
    S v ∧ d v < B + 8*(k : ℝ)*a := by
  induction walk with
  | start q =>
    obtain ⟨l,_,_⟩ := h.safe _ _ q
    exact ⟨l.1,by rw [Nat.cast_zero]; linarith [l.2.2]⟩
  | step _ e m ih =>
    refine ⟨m,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith [upper _ _ _ e,(tr _ _ _ e).2,ih.2]

theorem limited (h : Cover d E S A B Q) (tr : Triangle d E)
    (upper : ∀ x y w, E x y w → w ≤ 8*a)
    (guard : ∀ x, S x → A ≤ d x)
    (walk : Hops E S Q v k) (radius : (k : ℝ)*a ≤ p+a)
    (short : B ≤ A+2*p) (gap : 2*a ≤ p) :
    d v - 12*p < B ∧ B ≤ d v + 2*p := by
  have b := near h tr upper walk
  constructor <;> linarith [b.2,guard _ b.1]

theorem few_searches {t z : ℝ} (m : Ends (z-12*p) (z+2*p) p t k) (pos : 0 < p)
    (lt : z-12*p < t+p) : k ≤ 14 := by
  rcases end_tail m with rfl|b
  · omega
  · by_contra! no
    have g : (15 : ℝ) ≤ k := by exact_mod_cast (show 15 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right g pos.le]

/-- Add a common constant to all seed costs. -/
def Shift (H : ℝ) (Q : Offers V) (v : V) (z : ℝ) := ∃ x, Q v x ∧ z = H+x

theorem shift_walk {H c : ℝ} :
    Walk E (Shift H Q) v c ↔ ∃ z, Walk E Q v z ∧ c = H+z := by
  constructor
  · intro w
    induction w with
    | start s =>
      obtain ⟨z,q,eq⟩ := s
      exact ⟨_,.start q,eq⟩
    | step _ e ih =>
      obtain ⟨z,w,eq⟩ := ih
      exact ⟨_,.step w e,by linarith⟩
  · rintro ⟨z,w,rfl⟩
    induction w with
    | start q => exact .start ⟨_,q,rfl⟩
    | step _ e ih =>
      rw [← add_assoc]
      exact .step ih e

theorem shift_best {H c : ℝ} : Best E (Shift H Q) v (H+c) ↔ Best E Q v c := by
  constructor
  · rintro ⟨w,least⟩
    obtain ⟨x,p,eq⟩ := shift_walk.mp w
    refine ⟨(show x = c by linarith) ▸ p,?_⟩
    intro z m
    linarith [least _ (shift_walk.mpr ⟨z,m,rfl⟩)]
  · rintro ⟨w,least⟩
    refine ⟨shift_walk.mpr ⟨_,w,rfl⟩,?_⟩
    intro z m
    obtain ⟨x,p,eq⟩ := shift_walk.mp m
    linarith [least _ p]

#print axioms enough
#print axioms limited
#print axioms few_searches
#print axioms shift_walk
#print axioms shift_best
end
end WindowSSSP
