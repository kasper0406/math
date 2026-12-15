import CycleCut
namespace CycleSSSP
noncomputable section
variable {V : Type} (E : Graph V) (Q : Labels V)

inductive Hops : V → ℕ → Prop
  | start {x z} : Q x z → Hops x 0
  | step {x y w i} : Hops x i → E x y w → Hops y (i+1)

def Zone (D : Labels V) (k : ℕ) (v : V) :=
  ∃ i, i < k ∧ Hops (Inside E (Free D)) Q v i

variable {E Q} {P D F : Labels V} {v : V} {A B a c C : ℝ} {k i : ℕ}

theorem hop_lower (floor : ∀ x y w, E x y w → a ≤ w)
    (start : ∀ x z, Q x z → A ≤ z) (w : Walk E Q v c) :
    ∃ i, Hops E Q v i ∧ A+(i : ℝ)*a ≤ c := by
  induction w with
  | start m => exact ⟨0,.start m,by simpa using start _ _ m⟩
  | step _ e ih =>
    obtain ⟨i,u,l⟩ := ih
    refine ⟨i+1,.step u e,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith [floor _ _ _ e]

theorem hop_upper (upper : ∀ x y w, E x y w → w ≤ 2*a)
    (start : ∀ x z, Q x z → z < B) (w : Hops E Q v i) :
    ∃ z, Walk E Q v z ∧ z < B+2*(i : ℝ)*a := by
  induction w with
  | start m => exact ⟨_,.start m,by simpa using start _ _ m⟩
  | step _ e ih =>
    obtain ⟨z,u,l⟩ := ih
    refine ⟨_,.step u e,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith [upper _ _ _ e]

theorem fresh (p : Pending E P D Q B) (z : Zone E Q D k v) : Free D v := by
  obtain ⟨_,_,w⟩ := z
  cases w with
  | start m => exact (p.fromEdge _ _ m).1
  | step _ e => exact e.2.2

theorem zone_covers (d : Solves E P A D) (p : Pending E P D Q B)
    (pos : 0 < a) (floor : ∀ x y w, E x y w → a ≤ w)
    (width : B ≤ A+(k : ℝ)*a) : Includes E D Q B (Zone E Q D k) := by
  intro v c w lt
  obtain ⟨i,u,l⟩ := hop_lower (a:=a) (A:=A) (fun _ _ _ e => floor _ _ _ e.1)
    (fun _ _ q => (pending_path d p q).2) w
  refine ⟨i,?_,u⟩
  by_contra! h
  have b : (k : ℝ) ≤ i := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right b pos.le]

theorem zone_cost (d : Solves E P A D) (p : Pending E P D Q B)
    (pos : 0 < a) (upper : ∀ x y w, E x y w → w ≤ 2*a)
    (width : B ≤ A+(k : ℝ)*a) (z : Zone E Q D k v) (opt : Best E P c v C) :
    A ≤ C ∧ C < A+3*((k : ℝ)*a) := by
  have f := fresh p z
  obtain ⟨i,h,w⟩ := z
  obtain ⟨x,path,lt⟩ := hop_upper (a:=a) (B:=B) (fun _ _ _ e => upper _ _ _ e.1)
    (fun _ _ q => (p.fromEdge _ _ q).2.2) w
  constructor
  · by_contra! no
    obtain ⟨y,m,_⟩ := d.covers _ _ opt.1 no
    exact f ⟨_,m⟩
  · have hi : (i : ℝ) < k := by exact_mod_cast h
    linarith [opt.2.2 _ (extend_path d p path),mul_lt_mul_of_pos_right hi pos]

theorem three_only (x s t u z b : ℝ) (ab : s+b ≤ t) (bc : t+b ≤ u)
    (cd : u+b ≤ z) (first : x < s+3*b) (last : z ≤ x) : False := by
  linarith

theorem solve_slab (d : Solves E P A D) (p : Pending E P D Q B)
    (pos : 0 < a) (floor : ∀ x y w, E x y w → a ≤ w)
    (width : B ≤ A+(k : ℝ)*a) (order : A ≤ B)
    (sub : Solves (Inside E (Zone E Q D k)) Q B F) :
    Solves E P B (fun x z => D x z ∨ F x z) :=
  advance (fun x y w e => pos.le.trans (floor x y w e)) order d p
    (zone_covers d p pos floor width) (fun _ z => fresh p z) sub

#print axioms hop_lower
#print axioms hop_upper
#print axioms zone_covers
#print axioms zone_cost
#print axioms three_only
#print axioms solve_slab
end
end CycleSSSP
