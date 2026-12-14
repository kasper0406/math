import SmithWitnessEndpoint

/-! The two-letter equations follow from invariance under the unit shear
in each ordered pair. This works over finite fields as well. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] [Fintype D]
    {n : ℕ} {f w : D → ℕ} {F : Word n D → K}

def Raise (i j : D) (x y : Word n D) :=
  ∀ a, y a = x a ∨ (x a = i ∧ y a = j)

open scoped Classical in
def shear (i j : D) (F : Word n D → K) (x : Word n D) :=
  ∑ y, if Raise i j x y then F y else 0

/-- Fixed row content and linear equations for upper unitriangular
substitutions. A shear sends the basis vector i to i+j. -/
structure Fixed (f w : D → ℕ) (F : Word n D → K) : Prop where
  content : ∀ x, F x ≠ 0 → Content w x
  invariant : ∀ i j, f i < f j → ∀ x, shear i j F x = F x

def free (i j : D) (z y : Word n D) :=
  ∀ a, if z a = i ∨ z a = j then y a = i ∨ y a = j else y a = z a

def Slice (i j : D) (z : Word n D) (J H : Finset (Fin n)) (y : Word n D) :=
  free i j z y ∧ (∀ a ∈ J, y a = j) ∧ (∀ a ∈ H, y a = i)

open scoped Classical in
def value (i j : D) (z : Word n D) (J H : Finset (Fin n)) (F : Word n D → K) :=
  ∑ y, if Slice i j z J H y then F y else 0

variable {i j : D} {z : Word n D} {J H : Finset (Fin n)}

theorem Fixed.start (h : Fixed f w F) (hij : f i < f j)
    (hj : ∀ a ∈ J, z a = i ∨ z a = j) (hb : J.card < w j) :
    value i j z J ∅ F = 0 := by
  classical
  have hn : i ≠ j := fun e => hij.ne (congrArg f e)
  let x := fun a => if a ∈ J then j else if z a = i ∨ z a = j then i else z a
  have he (y : Word n D) : Slice i j z J ∅ y ↔ Raise i j x y := by
    constructor
    · rintro ⟨hy,hj',_⟩ a
      have hh := hy a
      dsimp [x]
      by_cases ha : a ∈ J
      · simp [ha,hj' a ha]
      split_ifs <;> grind
    · intro hy
      refine ⟨fun a => ?_,fun a ha => ?_,by simp⟩
      · have hh := hy a
        dsimp [x] at hh
        by_cases ha : a ∈ J
        · have := hj a ha
          grind
        grind
      · have hh := hy a
        simp [x,ha,Ne.symm hn] at hh
        exact hh
  have hx : places x j = J := by
    ext a
    simp only [places,mem_filter,mem_univ,true_and,x]
    grind
  have hf : F x = 0 := by
    by_contra he'
    have hc := h.content x he' j
    rw [hx] at hc
    exact hb.ne hc
  suffices value i j z J ∅ F = shear i j F x from this.trans ((h.invariant i j hij x).trans hf)
  exact sum_congr rfl fun y _ => by simp only [he]

theorem Fixed.zero (h : Fixed f w F) (hij : f i < f j)
    (hj : ∀ a ∈ J, z a = i ∨ z a = j) (hh : ∀ a ∈ H, z a = i ∨ z a = j)
    (hb : J.card + H.card < w j) : value i j z J H F = 0 := by
  classical
  have hn : i ≠ j := fun e => hij.ne (congrArg f e)
  induction H using Finset.induction_on generalizing J with
  | empty => exact h.start hij hj (by simpa using hb)
  | @insert a H ha ih =>
    rw [card_insert_of_notMem ha] at hb
    have hh' (b : Fin n) (hb : b ∈ H) := hh b (mem_insert_of_mem hb)
    have hza := hh a (mem_insert_self _ _)
    have h1 := ih hj hh' (by omega)
    have h2 := ih (J := insert a J) (fun b h => by
      rcases mem_insert.mp h with rfl | h
      · exact hza
      · exact hj _ h) hh' (by have := card_insert_le a J; omega)
    suffices value i j z J (insert a H) F = value i j z J H F - value i j z (insert a J) H F by
      rw [this,h1,h2,sub_zero]
    unfold value
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hL : Slice i j z J (insert a H) y ↔ Slice i j z J H y ∧ y a = i := by
      simp only [Slice,forall_mem_insert]; tauto
    have hR : Slice i j z (insert a J) H y ↔ Slice i j z J H y ∧ y a = j := by
      simp only [Slice,forall_mem_insert]; tauto
    by_cases hbase : Slice i j z J H y
    · have he := hbase.1 a
      rw [ite_eq_left hza] at he
      rcases he with he | he <;> simp [hL,hR,hbase,he,hn,Ne.symm hn]
    simp [hL,hR,hbase]

theorem Fixed.relations (h : Fixed f w F) : Relations f w F := by
  classical
  refine ⟨h.content,fun i j hij z S hs => ?_⟩
  let J := S.filter (fun a => z a = j)
  let H := S.filter (fun a => z a = i)
  have hn : i ≠ j := fun e => hij.ne (congrArg f e)
  have hd : Disjoint J H := disjoint_left.mpr fun a ha hb =>
    hn ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  have hb : J.card + H.card < w j := by
    rw [← card_union_of_disjoint hd]
    exact lt_of_le_of_lt (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) hs
  have he (y : Word n D) : Mix i j z S y ↔ Slice i j z J H y := by
    constructor
    · intro hy
      refine ⟨fun a => ?_,fun a ha => ?_,fun a ha => ?_⟩
      · have := hy a
        grind
      · exact ((hy a).resolve_right (fun h => h.1 (mem_filter.mp ha).1)).trans
          (mem_filter.mp ha).2
      · exact ((hy a).resolve_right (fun h => h.1 (mem_filter.mp ha).1)).trans
          (mem_filter.mp ha).2
    · rintro ⟨hy,hj,hi⟩ a
      have ha := hy a
      by_cases hs : a ∈ S
      · have hi' : z a = i → y a = i := fun e => hi a (mem_filter.mpr ⟨hs,e⟩)
        have hj' : z a = j → y a = j := fun e => hj a (mem_filter.mpr ⟨hs,e⟩)
        grind
      grind
  have hz := h.zero (z := z) hij (fun _ ha => Or.inr (mem_filter.mp ha).2)
    (fun _ ha => Or.inl (mem_filter.mp ha).2) hb
  exact Eq.trans (sum_congr rfl fun y _ => by simp only [he,J,H]) hz

#print axioms Fixed.relations
end
end SmithMixed.Flag.Joint.Highest
