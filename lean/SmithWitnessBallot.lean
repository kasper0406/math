import SmithWordOrbit
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort

/-! A linear system of two-letter equations for coefficient tables.
It is enough to impose the relations with some coordinates fixed and
the remaining two-letter positions free. No division by factorials. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {n : ℕ}

def places (x : Word n D) (i : D) := univ.filter (fun a => x a = i)

def col (x : Word n D) (a : Fin n) : ℕ :=
  ((places x (x a)).filter (· < a)).card

def key (f : D → ℕ) (x : Word n D) := toLex (fun a => f (x a))

def Content (w : D → ℕ) (x : Word n D) := ∀ i, (places x i).card = w i

def Mix (i j : D) (z : Word n D) (S : Finset (Fin n)) (x : Word n D) :=
  ∀ a, x a = z a ∨ (a ∉ S ∧ (z a = i ∨ z a = j) ∧ (x a = i ∨ x a = j))

open scoped Classical in
def test (i j : D) (z : Word n D) (S : Finset (Fin n)) (F : Word n D → K) :=
  ∑ x, if Mix i j z S x then F x else 0

structure Relations (f w : D → ℕ) (F : Word n D → K) : Prop where
  content : ∀ x, F x ≠ 0 → Content w x
  vanish : ∀ i j, f i < f j → ∀ (z : Word n D) (S : Finset (Fin n)),
    S.card < w j → test i j z S F = 0

def First (f : D → ℕ) (F : Word n D → K) (x : Word n D) :=
  F x ≠ 0 ∧ ∀ y, F y ≠ 0 → key f x ≤ key f y

variable {f w : D → ℕ} {F H : Word n D → K} {x : Word n D}

theorem Relations.subtract (h : Relations f w F) (h' : Relations f w H) (c : K) :
    Relations f w (fun x => F x - c * H x) := by
  classical
  constructor
  · intro y hy
    by_cases he : F y = 0
    · exact h'.content y (fun hh => hy (by rw [he,hh,mul_zero,sub_zero]))
    exact h.content y he
  intro i j hij z S hs
  have he : test i j z S (fun x => F x - c * H x) = test i j z S F - c * test i j z S H := by
    unfold test
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split <;> simp
  rw [he,h.vanish i j hij z S hs,h'.vanish i j hij z S hs,mul_zero,sub_zero]

omit [Fintype D] [DecidableEq D] in
theorem First.agree (hx : First f F x) {y : Word n D} (hy : F y ≠ 0)
    {p : Fin n} (h : ∀ a, a ≤ p → y a ≠ x a → f (y a) < f (x a)) :
    ∀ a, a ≤ p → y a = x a := by
  classical
  intro a ha
  by_contra he
  let S := univ.filter (fun b => y b ≠ x b)
  have hn : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  let b := S.min' hn
  have hb : b ≤ a := S.min'_le _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hne := (mem_filter.mp (S.min'_mem hn)).2
  have hlt : key f y < key f x := by
    refine ⟨b,fun i hi => ?_,h b (hb.trans ha) hne⟩
    exact congrArg f (by by_contra hi'; exact hi.not_ge (S.min'_le i (mem_filter.mpr ⟨mem_univ _,hi'⟩)))
  exact (hx.2 y hy).not_gt hlt

theorem Relations.ballot (h : Relations f w F) (hx : First f F x)
    (p : Fin n) (i : D) (hi : f i < f (x p)) :
    col x p < ((places x i).filter (· < p)).card := by
  classical
  let j := x p
  have hn : i ≠ j := fun he => hi.ne (congrArg f he)
  let A := (places x i).filter (· < p)
  let B := (places x j).filter (fun a => ¬a ≤ p)
  let S := A ∪ B
  by_contra! hle
  have hh : S.card < w j := by
    have hc : ((places x j).filter (· ≤ p)).card + B.card = w j :=
      (card_filter_add_card_filter_not (s := places x j) (fun a => a ≤ p)).trans
        (h.content x hx.1 j)
    have hlt : col x p < ((places x j).filter (· ≤ p)).card := by
      apply card_lt_card
      refine ⟨fun a ha => mem_filter.mpr
        ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.le⟩,fun he => ?_⟩
      exact (lt_irrefl p) (mem_filter.mp (he (show p ∈ (places x j).filter (· ≤ p) by
        simp [places,j]))).2
    exact lt_of_le_of_lt (card_union_le A B) (by change A.card ≤ col x p at hle; omega)
  have hz := h.vanish i j hi x S hh
  unfold test at hz
  rw [sum_eq_single x] at hz
  · exact hx.1 (by simpa [Mix] using hz)
  · intro y _ hne
    split
    · rename_i hmix
      by_contra hy
      have ha := hx.agree (p := p) (y := y) hy (fun a hap hdiff => by
        obtain ⟨hs,hx',hy'⟩ := (hmix a).resolve_left hdiff
        have hni : x a ≠ i := by
          intro hei
          rcases hap.eq_or_lt with he | hl
          · exact hn (by rw [← hei,he])
          · exact hs (mem_union_left _ (mem_filter.mpr ⟨by simp [places,hei],hl⟩))
        have hxj := hx'.resolve_left hni
        have hyi := hy'.resolve_right (fun he => hdiff (he.trans hxj.symm))
        rw [hyi,hxj]
        exact hi)
      have hm : places x j ⊆ places y j := by
        intro a he
        have hxa := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases le_or_gt a p with hp | hp
        · exact (ha _ hp).trans hxa
        exact ((hmix a).resolve_right (fun hh => hh.1
          (mem_union_right _ (mem_filter.mpr ⟨he,hp.not_ge⟩)))).trans hxa
      have heq := eq_of_subset_of_card_le hm
        ((h.content y hy j).trans (h.content x hx.1 j).symm).le
      apply hne
      funext a
      rcases hmix a with hh | ⟨_,hxa,hya⟩
      · exact hh
      have hu : x a = j ↔ y a = j := by
        simpa [places] using (show a ∈ places x j ↔ a ∈ places y j by rw [heq])
      rcases hxa with hi | hj
      · exact (hya.resolve_right (fun h => hn (hi.symm.trans (hu.mpr h)))).trans hi.symm
      exact (hu.mp hj).trans hj.symm
    · rfl
  · simp

#print axioms Relations.ballot
end
end SmithMixed.Flag.Joint.Highest
