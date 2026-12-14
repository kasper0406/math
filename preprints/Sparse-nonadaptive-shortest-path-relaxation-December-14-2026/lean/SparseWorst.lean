import SparseWalks
import SparseGraph
import Mathlib.Data.Fintype.EquivFin

/-! A finite square lower bound for paths in a fixed sequence of blocks
of arcs. The digraph and path family are constructed before the blocks. -/
namespace SparseWords
noncomputable section
open Finset SparseGraph
open scoped Classical
variable {V : Type} [Fintype V] {n d b l m : ℕ}

def arc (g : Arcs V) (x y : V) := (x,y) ∈ g

omit [Fintype V] in
theorem hit_count (g : Arcs V) (S : Finset V) :
    ∑ x ∈ S, deg (arc g) S x = hits g S := by
  let T := g.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  have maps : ∀ e ∈ T, Prod.fst e ∈ S := fun _ h => (mem_filter.mp h).2.1
  have h := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  change _ = T.card
  rw [← h]
  refine sum_congr rfl fun x hx => ?_
  unfold deg
  apply card_bij (fun y _ => (x,y))
  · intro y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).2,hx,(mem_filter.mp hy).1⟩,rfl⟩
  · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
  · rintro ⟨u,v⟩ he
    obtain ⟨ht,rfl⟩ := mem_filter.mp he
    obtain ⟨e,_,vs⟩ := mem_filter.mp ht
    exact ⟨v,mem_filter.mpr ⟨vs,e⟩,rfl⟩

theorem out_count (g : Arcs V) (x : V) : deg (arc g) univ x = side g Prod.fst x := by
  unfold deg side
  apply card_bij (fun y _ => (x,y))
  · exact fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
  · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
  · rintro ⟨u,v⟩ he
    obtain ⟨e,rfl⟩ := mem_filter.mp he
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem in_count (g : Arcs V) (y : V) : deg (flip (arc g)) univ y = side g Prod.snd y := by
  unfold deg side
  apply card_bij (fun x _ => (x,y))
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ eq => (Prod.mk.inj eq).1
  · rintro ⟨u,v⟩ he
    obtain ⟨e,rfl⟩ := mem_filter.mp he
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem little_block {g t : Arcs V}
    (out : ∀ x, side g Prod.fst x = d) (inc : ∀ y, side g Prod.snd y ≤ 2*d)
    (thin : ∀ S : Finset V, 0 < S.card → S.card ≤ b → hits g S < 2*S.card)
    (sub : t ⊆ g) (cap : t.card ≤ 2*b) : Block (arc t) d 2 := by
  constructor
  · intro s
    rw [hit_count,mul_comm]
    by_cases small : s.card ≤ b
    · by_cases emp : s.card = 0
      · simp [card_eq_zero.mp emp,hits]
      · refine le_trans (card_le_card ?_) (thin s (by omega) small).le
        intro e h
        exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact le_trans (card_filter_le _ _) (by omega)
  · intro x
    rw [out_count]
    have lim := out x
    refine le_trans (card_le_card ?_) (show side g Prod.fst x ≤ 2*d by omega)
    exact fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  · intro y
    rw [in_count]
    refine le_trans (card_le_card ?_) (inc y)
    exact fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem deg_atleast (E : V → V → Prop) (x : V) (f : Fin 4 → V)
    (inj : Function.Injective f) (good : ∀ j, E x (f j)) : 4 ≤ deg E univ x := by
  have four : (univ.image f).card = 4 := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  refine le_trans four.ge (card_le_card ?_)
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,good j⟩

theorem partitioned {g : Arcs V} (out : ∀ x, side g Prod.fst x = m*4) :
    ∃ part : V → V → Fin m → Prop,
      (∀ x y i, part x y i → arc g x y) ∧
      (∀ x i, 4 ≤ deg (fun u v => part u v i) univ x) ∧
      (∀ x y i j, part x y i → part x y j → i = j) := by
  let N := fun x => univ.filter (fun y => arc g x y)
  let c (x : V) : (Fin m × Fin 4) ≃ ↥(N x) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact ((out_count g x).trans (out x)).symm)
  refine ⟨fun x y i => ∃ j, (c x (i,j)).val = y,?_,?_,?_⟩
  · rintro x y i ⟨j,rfl⟩
    exact (mem_filter.mp (c x (i,j)).property).2
  · intro x i
    have inj : Function.Injective (fun j => (c x (i,j)).val) :=
      fun _ _ h => (Prod.mk.inj ((c x).injective (Subtype.ext h))).2
    exact deg_atleast _ x _ inj (fun j => ⟨j,rfl⟩)
  · rintro x y i j ⟨a,rfl⟩ ⟨b,h⟩
    exact (Prod.mk.inj ((c x).injective (Subtype.ext h.symm))).1

def readAt (v : V) (p : List V) (i : ℕ) := p[i]?.getD v

/-- All objects on the input side are chosen before the schedule.
A successful path only needs a weakly increasing assignment to blocks. -/
theorem hard_family (v : V) (size : Fintype.card V = n)
    (large : 4*131072 ≤ n) (small : Small n 131072 b) (bs : b ≤ n) (bp : 0 < b)
    (len : 2*l ≤ b) :
    ∃ (g : Arcs V) (P : Finset (List V)),
      (∀ x, (x,x) ∉ g) ∧ g.card = n*131072 ∧ 32768^l ≤ P.card ∧
      (∀ p ∈ P, p.length = l+1 ∧ p.Nodup ∧ p.IsChain (arc g)) ∧
      ∀ B : ℕ → Arcs V, (∀ j, B j ⊆ g ∧ (B j).card ≤ 2*b) →
      4^l * (P.filter (fun p => ∃ σ, Fits (fun j => arc (B j)) (readAt v) l p σ)).card ≤
        2*n*P.card := by
  obtain ⟨g,loops,out,inc,thin⟩ := sparse size (by decide) large small
  obtain ⟨part,sub,four,disj⟩ := partitioned (m := 32768) out
  have cnt : g.card = n*131072 := by
    rw [← side_sum g Prod.fst,sum_const_nat (fun x _ => out x),card_univ,size]
  have atb : ∀ s : Finset V, s.card = b → ∑ x ∈ s, deg (arc g) s x < 2*b := by
    intro s eq
    rw [hit_count,← eq]
    exact thin s (eq.symm ▸ bp) eq.le
  obtain ⟨P,num,paths⟩ := richness (by omega) len atb (by decide) part sub four disj
  refine ⟨g,P,loops,cnt,num,paths,?_⟩
  intro B bounds
  have blocks := fun j => little_block out inc thin (bounds j).1 (bounds j).2
  have many : 131072^l ≤ 2*P.card*4^l := by
    rw [show (131072:ℕ) = 32768*4 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← size]
  refine fraction (x := readAt v) many ?_ (by decide) blocks (fun _ h => (mem_filter.mp h).2)
  intro p hp q hq same
  have pl := (paths p (mem_filter.mp hp).1).1
  have ql := (paths q (mem_filter.mp hq).1).1
  apply List.ext_getElem (pl.trans ql.symm)
  intro i hi hj
  simpa only [readAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] using same i (by omega)

#print axioms little_block
#print axioms partitioned
#print axioms hard_family
end
end SparseWords
