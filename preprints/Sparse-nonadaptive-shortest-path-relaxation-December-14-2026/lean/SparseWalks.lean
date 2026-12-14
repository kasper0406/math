import SparseCounting
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Pi

namespace SparseWords
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {b l : ℕ} {E : V → V → Prop}

/-- Only the number of arcs on b-sets is needed for path existence. -/
theorem dfs (size : b ≤ Fintype.card V) (out : ∀ x, 4 ≤ deg E univ x)
    (thin : ∀ s : Finset V, s.card = b → ∑ x ∈ s, deg E s x < 2*b)
    (len : 2*l ≤ b) :
    ∃ p : List V, p.length = l+1 ∧ p.Nodup ∧ p.IsChain E := by
  suffices run : ∀ fuel : ℕ, ∀ (s : Finset V) (p : List V), s.card ≤ b →
      2*(b-s.card) + p.length ≤ fuel →
      p.Nodup → p.IsChain (flip E) → (∀ x ∈ p, x ∈ s) →
      (∀ x ∈ s, x ∉ p → ∀ y, E x y → y ∈ s) →
      ∃ q : List V, q.length = l+1 ∧ q.Nodup ∧ q.IsChain E by
    exact run (2*b) ∅ [] (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s p cap steps nd chain visited closed
    by_cases stop : s.card = b
    · let done := s \ p.toFinset
      have count : done.card * 4 ≤ ∑ x ∈ s, deg E s x := by
        rw [← sum_const_nat (f := fun _ : V => 4) (fun _ _ => rfl)]
        refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset
          (f := deg E s) (show done ⊆ s from sdiff_subset))
        intro x hx
        have m := mem_sdiff.mp hx
        refine (out x).trans (deg_sub ?_)
        intro y _ e
        exact ⟨closed x m.1 (fun h => m.2 (List.mem_toFinset.mpr h)) y e,e⟩
      have few := count.trans_lt (thin s stop)
      have rest : (s ∩ p.toFinset).card ≤ p.length :=
        (card_le_card inter_subset_right).trans (List.toFinset_card_le _)
      have sum : done.card + (s ∩ p.toFinset).card = s.card :=
        card_sdiff_add_card_inter _ _
      have enough : l+1 ≤ p.length := by omega
      refine ⟨(p.take (l+1)).reverse,by simp [List.length_take,enough],
        List.nodup_reverse.mpr (nd.sublist (List.take_sublist _ _)),?_⟩
      exact List.isChain_reverse.mpr (chain.take _)
    have push (y : V) (fresh : y ∉ s) (next : List.IsChain (flip E) (y::p)) :
        ∃ q : List V, q.length = l+1 ∧ q.Nodup ∧ q.IsChain E := by
      have cnt := card_insert_of_notMem fresh
      have prev : y ∉ p := fun h => fresh (visited y h)
      refine ih (2*(b-(insert y s).card)+(y::p).length) (by simp only [List.length_cons]; omega)
        (insert y s) (y::p) (by omega) le_rfl (List.nodup_cons.mpr ⟨prev,nd⟩) next ?_ ?_
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|a
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (visited x a)
      intro x hx np z edge
      simp only [List.mem_cons,not_or] at np
      exact mem_insert_of_mem (closed x ((mem_insert.mp hx).resolve_left np.1) np.2 z edge)
    cases p with
    | nil =>
      obtain ⟨y,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show s.card < (univ : Finset V).card by rw [card_univ]; omega)
      exact push y fresh (List.isChain_singleton _)
    | cons x p =>
      by_cases cont : ∃ y, E x y ∧ y ∉ s
      · obtain ⟨y,e,fresh⟩ := cont
        exact push y fresh (List.IsChain.cons_cons e chain)
      simp only [List.length_cons] at steps
      refine ih (2*(b-s.card)+p.length) (by omega) s p cap le_rfl (List.nodup_cons.mp nd).2
        chain.tail (fun a ha => visited a (List.mem_cons_of_mem _ ha)) ?_
      intro a ha np y e
      by_cases same : a = x
      · subst a
        exact by_contra fun no => cont ⟨y,e,no⟩
      exact closed a ha (by simp [same,np]) y e

variable {m : ℕ}

theorem distinct_paths (mp : 0 < m) (bound : l ≤ Fintype.card V)
    (part : V → V → Fin m → Prop)
    (disj : ∀ x y i j, part x y i → part x y j → i = j)
    (p : (V → Fin m) → List V)
    (h : ∀ f, (p f).length = l+1 ∧ (p f).Nodup ∧ (p f).IsChain
      (fun x y => part x y (f x))) :
    m^l ≤ (univ.image p).card := by
  let T := (univ : Finset (V → Fin m))
  have fiber (q : List V) (hq : q ∈ T.image p) :
      (T.filter (fun f => p f = q)).card ≤ m ^ (Fintype.card V - l) := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp hq
    let used := ((p f).take l).toFinset
    have cnt : used.card = l := by
      rw [show used = ((p f).take l).toFinset by rfl,
        List.toFinset_card_of_nodup ((h f).2.1.sublist (List.take_sublist l _)),
        List.length_take,(h f).1]
      omega
    let rest := {v : V // v ∉ used}
    have rc : Fintype.card rest = Fintype.card V - l := by
      unfold rest
      rw [Fintype.card_subtype_compl,
        Fintype.card_coe,cnt]
    let Q := T.filter (fun g => p g = p f)
    let enc : ↥Q → (rest → Fin m) := fun g v => g.1 v.1
    have inj : Function.Injective enc := by
      intro g k eq
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ used
      · obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
        rw [List.getElem_take] at e
        have lim : i+1 < (p f).length := by
          rw [List.length_take] at hi
          have := (h f).1
          omega
        have same (z : ↥Q) : part v (p f)[i+1] (z.val v) := by
          have c := (h z.val).2.2
          rw [(mem_filter.mp z.property).2] at c
          simpa only [e] using c.getElem i lim
        exact disj _ _ _ _ (same g) (same k)
      · exact congrFun eq ⟨v,hv⟩
    have est := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,rc] at est
    exact est
  have count : T.card ≤ (T.image p).card * m^(Fintype.card V - l) := by
    have cover : T ⊆ (T.image p).biUnion (fun q => T.filter (fun f => p f = q)) :=
      fun f hf => mem_biUnion.mpr ⟨p f,mem_image_of_mem p hf,mem_filter.mpr ⟨hf,rfl⟩⟩
    refine le_trans ((card_le_card cover).trans card_biUnion_le) ?_
    rw [← sum_const_nat (f := fun _ : List V => m^(Fintype.card V - l)) (fun _ _ => rfl)]
    exact sum_le_sum fiber
  have sz : T.card = m ^ Fintype.card V := by
    simp [T]
  rw [sz,show m ^ Fintype.card V = m^l * m^(Fintype.card V - l)
    by rw [← pow_add,Nat.add_sub_of_le bound]] at count
  exact Nat.le_of_mul_le_mul_right count (pow_pos mp _)

theorem richness (size : b ≤ Fintype.card V) (len : 2*l ≤ b)
    (thin : ∀ s : Finset V, s.card = b → ∑ x ∈ s, deg E s x < 2*b)
    (mp : 0 < m) (part : V → V → Fin m → Prop)
    (sub : ∀ x y i, part x y i → E x y)
    (out : ∀ x i, 4 ≤ deg (fun u v => part u v i) univ x)
    (disj : ∀ x y i j, part x y i → part x y j → i = j) :
    ∃ P : Finset (List V), m^l ≤ P.card ∧
      ∀ p ∈ P, p.length = l+1 ∧ p.Nodup ∧ p.IsChain E := by
  have find (f : V → Fin m) :
      ∃ p : List V, p.length = l+1 ∧ p.Nodup ∧ p.IsChain (fun x y => part x y (f x)) := by
    refine dfs size (fun x => out x (f x)) ?_ len
    intro s eq
    refine lt_of_le_of_lt (sum_le_sum ?_) (thin s eq)
    exact fun x _ => deg_sub (fun y hy e => ⟨hy,sub x y _ e⟩)
  choose p h using find
  refine ⟨univ.image p,distinct_paths mp (by omega) part disj p h,?_⟩
  intro q hq
  obtain ⟨f,_,rfl⟩ := mem_image.mp hq
  exact ⟨(h f).1,(h f).2.1,(h f).2.2.imp (fun x y h => sub x y _ h)⟩

#print axioms dfs
#print axioms distinct_paths
#print axioms richness
end
end SparseWords
